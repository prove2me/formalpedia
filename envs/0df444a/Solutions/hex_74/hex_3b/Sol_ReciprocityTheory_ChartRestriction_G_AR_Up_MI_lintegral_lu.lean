-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.MI.lintegral_lu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:16:57.132333+00:00
-- url     : https://prove2.me/submissions/650fcf9b-5187-4fe7-b29f-7799cd4b4b6d

import Definitions.hex_47.hex_e0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfE
import Definitions.hex_42.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfF
import Theorems.hex_42.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_measurableSet_sS
import Theorems.hex_ff.hex_d2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_det_luD__b54dad62ec55
import Theorems.hex_7c.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_BC_subset_image
import Theorems.hex_de.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_hasFDerivAt_lu
import Theorems.hex_8e.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_lu_injOn
import Theorems.hex_d6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_volume_BC_compl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
open Matrix MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.MI
theorem _root_.solution (g : (Ix ι r → ℂ) → ENNReal) :
    ∫⁻ v, g v = ∫⁻ w in sS ι r, ENNReal.ofReal (Complex.normSq (jac w)) * g (lu w) := by
  have hae : ∀ᵐ v ∂(volume : Measure (Ix ι r → ℂ)), v ∈ lu '' sS ι r := by
    refine measure_mono_null (fun v hv => ?_) (volume_BC_compl (ι := ι) (r := r))
    exact fun hB => hv (BC_subset_image (ι := ι) (r := r) hB)
  rw [show ∫⁻ v, g v = ∫⁻ v in lu '' sS ι r, g v by rw [Measure.restrict_eq_self_of_ae_mem hae],
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_sS
      (fun w _ => (hasFDerivAt_lu w).hasFDerivWithinAt) lu_injOn g]
  refine setLIntegral_congr_fun (measurableSet_sS (ι := ι) (r := r)) (fun w _ => ?_)
  rw [det_luD', abs_of_nonneg (Complex.normSq_nonneg _)]
  rfl
end ReciprocityTheory.ChartRestriction.G.AR.Up.MI
