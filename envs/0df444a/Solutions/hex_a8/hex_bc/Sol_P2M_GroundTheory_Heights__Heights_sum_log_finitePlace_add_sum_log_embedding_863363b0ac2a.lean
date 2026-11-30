-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_sum_log_finitePlace_add_sum_log_embedding_863363b0ac2a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:44:24.994553+00:00
-- url     : https://prove2.me/submissions/2de6188e-2464-4119-927b-b70c0c3467f3

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {t : K} (ht : t ≠ 0) :
    (∑ᶠ v : FinitePlace K, Real.log (v t)) + ∑ σ : K →+* ℂ, Real.log ‖σ t‖ = 0 := by
  have hfin : (Function.mulSupport fun w : FinitePlace K ↦ w t).Finite :=
    FinitePlace.hasFiniteMulSupport ht
  have hprod := FinitePlace.prod_eq_inv_abs_norm ht
  rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset) _
    (fun w hw ↦ Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hw))] at hprod
  have h1 : (∑ᶠ v : FinitePlace K, Real.log (v t)) = Real.log (|(Algebra.norm ℚ t : ℝ)|⁻¹) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
    · rw [← Real.log_prod, hprod]
      · simp
      · intro w _
        exact (FinitePlace.pos_iff.mpr ht).ne'
    · intro w hw
      have h1' : w t ≠ 1 := fun h ↦ hw (by show Real.log (w t) = 0; rw [h, Real.log_one])
      exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr h1')
  have h2 : ∑ σ : K →+* ℂ, Real.log ‖σ t‖ = Real.log |(Algebra.norm ℚ t : ℝ)| := by
    rw [← Real.log_prod (fun σ _ ↦ norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr ht))]
    congr 1
    have h3 := Algebra.norm_eq_prod_embeddings ℚ ℂ t
    have h4 : ∏ σ : K →+* ℂ, σ t = ∏ σ : K →ₐ[ℚ] ℂ, σ t :=
      Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun σ ↦ rfl
    rw [← norm_prod, h4, ← h3, eq_ratCast, Complex.norm_ratCast]
  rw [h1, h2, Real.log_inv, neg_add_cancel]
end GroundTheory.Heights₂.Heights
