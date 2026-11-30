-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.xN_not_mem_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:37:39.14385+00:00
-- url     : https://prove2.me/submissions/b6de75ec-f92f-486b-915c-87c42a6ff158

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (p : ℕ) {W : Ideal (MRing ι)} (hW : W ≠ ⊤) :
    (xN : MRing (Tb ι)) ∉ twist p W := by
  classical
  haveI : Nontrivial (MRing ι ⧸ W) := Ideal.Quotient.nontrivial_iff.mpr hW
  let θ : MRing (Tb ι) →+* Polynomial (MRing ι ⧸ W) :=
    (aeval (fun q : Σ o, Tb ι o => match q with
      | ⟨none, j⟩ => if j = (0 : Fin 2) then Polynomial.X else 0
      | ⟨some k, i⟩ => Polynomial.C (Ideal.Quotient.mk W (X ⟨k, i⟩))) :
        MRing (Tb ι) →ₐ[ℤ] Polynomial (MRing ι ⧸ W)).toRingHom
  have hinc : ∀ f : MRing ι, θ (inc f) = Polynomial.C (Ideal.Quotient.mk W f) := by
    intro f
    have : (θ.comp inc) = (Polynomial.C.comp (Ideal.Quotient.mk W)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [θ, inc]
      · intro i; simp [θ, inc, oldIdx]
    exact congrArg (fun g => g f) this
  have h1 : θ (xN) = Polynomial.X := by
    simp only [θ, xN, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    exact if_pos rfl
  have h2 : θ (yN) = 0 := by
    simp only [θ, yN, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    exact if_neg (show ¬ ((1 : Fin 2) = 0) by decide)
  have hle : twist p W ≤ (Ideal.span {(Polynomial.X : Polynomial (MRing ι ⧸ W)) ^ 2}).comap θ := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) ?_
    · rw [Ideal.mem_comap, Ideal.mem_comap, hinc, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      simp
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show quad p ∈ (Ideal.span {(Polynomial.X : Polynomial (MRing ι ⧸ W)) ^ 2}).comap θ
      rw [Ideal.mem_comap]
      simp only [quad, map_add, map_mul, map_pow, h1, h2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact Ideal.mem_span_singleton_self _
  intro hx
  have h3 := hle hx
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h3
  rw [h1, Polynomial.X_pow_dvd_iff] at h3
  have := h3 1 (by norm_num)
  simp at this
end GlobalTheory.CompanionTheory.Ar.Tw
