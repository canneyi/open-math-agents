import FormalConjectures.Millennium.BSD
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.strongBSD.R1 of The Birch and Swinnerton-Dyer (BSD) Conjecture — strongBSD
-- Credit: @canneyi
-- Each hypothesis becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The strong conjecture asks for four things about an elliptic curve E over ℚ: a meromorphic
-- continuation of the L-series, its order at s = 1, finiteness of the Tate-Shafarevich group Ш(E),
-- and the leading coefficient. This file separates the arithmetic finiteness from the analysis
-- and splits the finiteness of Ш(E) into a known part and an open part.
--
-- First hypothesis (a theorem, by descent): Ш(E)[p] is finite for every prime p. The case p = 2
--     is proved on this site as step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.
-- Second hypothesis (open): Ш(E) has finite exponent, that is, one nonzero integer kills it.
-- Third hypothesis (open): the weak conjecture. A continuation exists and its order at s = 1 is
--     the rank of E(ℚ).
-- Fourth hypothesis (open): the leading coefficient at s = 1 of every continuation is the BSD
--     quotient. By uniqueness of the continuation it does not matter which one is taken.
--
-- Proof of the implication. Group theory, valid in every abelian group A: if A[p] is finite for
-- every prime p, then A[n] is finite for every n ≠ 0, by induction on n along a prime factor
-- (the fibres of multiplication by p are cosets of A[p]). With the second hypothesis, Ш(E) is its
-- own n-torsion for one n ≠ 0, so it is finite. The continuation of the third hypothesis then
-- carries the order, and the fourth hypothesis gives its leading coefficient.
--
-- The fibre lemma is the lemma of the same name in reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.lean
-- (@carterleffen), with 2 replaced by any natural number.

namespace OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Finite {x : E.tateShafarevich // p • x = 0}

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : E.tateShafarevich, n • x = 0

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      meromorphicTrailingCoeffAt L 1 = WeierstrassCurve.Affine.NumberField.bsdQuotient E

theorem fiber_finite {A : Type*} [AddCommGroup A] {p : ℕ} (hK : {a : A | p • a = 0}.Finite)
    (z : A) : {w : A | p • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, p • w₀ = z
  · obtain ⟨w₀, h₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, show w₀ + (w - w₀) = w by abel⟩
    change p • (w - w₀) = 0
    rw [nsmul_sub, show p • w = z from hw, h₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

theorem torsion_finite {A : Type*} [AddCommGroup A]
    (hK : ∀ p : ℕ, p.Prime → {a : A | p • a = 0}.Finite) (n : ℕ) :
    n ≠ 0 → {a : A | n • a = 0}.Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hn1
    · exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha
    · obtain ⟨p, hp, m, rfl⟩ : ∃ p : ℕ, p.Prime ∧ ∃ m : ℕ, n = p * m :=
        ⟨n.minFac, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hn
      have hlt : m < p * m :=
        calc m < 2 * m := by omega
          _ ≤ p * m := Nat.mul_le_mul_right m hp.two_le
      refine ((ih m hlt hm0).preimage' (f := fun a : A ↦ p • a)
        fun b _ ↦ fiber_finite (hK p hp) b).subset fun a ha ↦ ?_
      change m • p • a = 0
      rw [smul_smul, mul_comm]
      exact ha

theorem main : H1 → H2 → H3 → H4 → type_of% @WeierstrassCurve.Affine.Rat.strongBSD := by
  intro h1 h2 h3 h4 E hE
  obtain ⟨n, hn, hx⟩ := h2 E
  obtain ⟨L, hL, ho⟩ := h3 E
  have hs : {a : E.tateShafarevich | n • a = 0}.Finite :=
    torsion_finite (fun p hp ↦ Set.finite_coe_iff.mp (h1 E p hp)) n hn
  have hfin : Finite E.tateShafarevich :=
    Set.finite_univ_iff.mp (hs.subset fun a _ ↦ hx a)
  exact ⟨L, hL, ho, hfin, h4 E L hL⟩

end OMA.R_WeierstrassCurve_Affine_Rat_strongBSD_R1
