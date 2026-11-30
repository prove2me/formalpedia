-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_measurable_cutExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:07:31.464136+00:00
-- url     : https://prove2.me/submissions/b9647a01-78e3-4975-b8db-e20ae385bef0

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_dd.hex_f1.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_continuous_ev
import Theorems.hex_f9.hex_7f.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_measurable_gt
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (n : ℕ) (z : M → V n) (hz : IsLocalHomeomorph z)
    (g : Fin n → M → ℂ) (hg : ∀ i, Holo n z (g i)) (ph : M → ℝ) (hph : SmoothR n z ph) (r : ℝ)
    (c : M → ℂ) (W : M → Set M) (m : ℝ) (χ : ℝ → ℝ) (hχ : IsCutoff χ) (ε : ℝ)
    (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) :
    Measurable (cutExt n z g ph r c W χ ε) := by
  have hev := fx_continuous_ev n z hz g hg ph hph r
  have hχc : Continuous χ := hχ.1.continuous
  have h1 : Measurable fun x => (χ (ev n g ph r x / ε ^ 2) : ℂ) :=
    (Complex.continuous_ofReal.comp (hχc.comp (hev.div_const _))).measurable
  unfold cutExt
  exact h1.mul (fx_measurable_gt n z hz g hg ph r c W m hS hL)
end ReciprocityTheory.L2DbarEstimates.I
