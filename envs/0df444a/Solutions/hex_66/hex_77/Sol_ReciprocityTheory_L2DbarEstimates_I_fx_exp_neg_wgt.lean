-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_exp_neg_wgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:17:28.416314+00:00
-- url     : https://prove2.me/submissions/f3366a4e-a033-479f-8523-aea2b18defa4

import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
import Definitions.hex_fa.hex_0c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedC
import Definitions.hex_0d.hex_30.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FxExpNegWgtLeShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} (n : ℕ) (g : Fin n → M → ℂ) (ph ph2 : M → ℝ) (r : ℝ) (j : ℕ)
    (δ : ℝ) (x : M) (h : 0 < ev n g ph r x + δ ^ 2) :
    Real.exp (-wgt n g ph ph2 r j δ x) =
      Real.exp (-ph2 x - ((n : ℝ) + j) * ph x) * (ev n g ph r x + δ ^ 2) ^ (-(n : ℝ)) := by
  unfold wgt lw
  rw [Real.rpow_def_of_pos h, ← Real.exp_add]
  congr 1; ring
end ReciprocityTheory.L2DbarEstimates.I
