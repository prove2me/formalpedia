-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RgStepFam_mul_entry_le__75d60dea5503
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:31:29.544484+00:00
-- url     : https://prove2.me/submissions/98ab5776-352e-462c-92d6-0166dcbdacf8

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
import Definitions.hex_b9.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyInduction
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStepFam
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.CompanionTheory.RgStepFam
theorem _root_.solution (x y : Matrix (Fin n) (Fin n) ℂ) {B : ℝ} (hy : ∀ i j, ‖y i j‖ ≤ B) (j k : Fin n) :
    ‖(y * x) j k‖ ≤ (∑ a, ∑ b, ‖x a b‖) * B := by
  rw [Matrix.mul_apply]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hy j k)
  calc _ ≤ ∑ l, ‖x l k‖ * B := (norm_sum_le _ _).trans (sum_le_sum fun l _ => by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hy j l) (norm_nonneg _))
    _ = (∑ l, ‖x l k‖) * B := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum fun l _ => single_le_sum (f := fun b => ‖x l b‖) (fun b _ => norm_nonneg _) (mem_univ k)) hB
end GlobalTheory.CompanionTheory.RgStepFam
