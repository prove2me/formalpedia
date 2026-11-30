-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_norm_cutExt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:35:01.880129+00:00
-- url     : https://prove2.me/submissions/63a1dd69-6a8e-43fd-ba17-15225853b7a2

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA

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
theorem _root_.solution {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (ph : M → ℝ) (r : ℝ) (c : M → ℂ) (W : M → Set M) (χ : ℝ → ℝ)
    (hχ : IsCutoff χ) (ε : ℝ) (x : M) :
    ‖cutExt n z g ph r c W χ ε x‖ ≤ ‖gt n z g c W x‖ := by
  unfold cutExt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := hχ.2.2.2.1 (ev n g ph r x / ε ^ 2)
  have habs : |χ (ev n g ph r x / ε ^ 2)| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], h.2⟩
  calc |χ (ev n g ph r x / ε ^ 2)| * ‖gt n z g c W x‖ ≤ 1 * ‖gt n z g c W x‖ :=
        mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = ‖gt n z g c W x‖ := one_mul _
end ReciprocityTheory.L2DbarEstimates.I
