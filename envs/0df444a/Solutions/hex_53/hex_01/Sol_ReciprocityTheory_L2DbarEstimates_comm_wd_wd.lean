-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.comm_wd_wd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T05:31:30.192552+00:00
-- url     : https://prove2.me/submissions/886f7bba-d87f-43a3-bfb0-6f47abf72336

import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Theorems.hex_1a.hex_52.Thm_ReciprocityTheory_L2DbarEstimates_comm_fderiv_wd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates
theorem _root_.solution {n : ℕ} (g : V n → ℂ) (y : V n) (hg : ContDiffAt ℝ 2 g y) (j k : Fin n) :
    wd n j (wd n k g) y = wd n k (wd n j g) y := by
  have S := hg.isSymmSndFDerivAt (by simp)
  have e1 : wd n j (wd n k g) y = (fderiv ℝ (wd n k g) y (bas n j)
      - Complex.I * fderiv ℝ (wd n k g) y (Complex.I • bas n j)) / 2 := rfl
  have e2 : wd n k (wd n j g) y = (fderiv ℝ (wd n j g) y (bas n k)
      - Complex.I * fderiv ℝ (wd n j g) y (Complex.I • bas n k)) / 2 := rfl
  rw [e1, e2, comm_fderiv_wd g y hg k (bas n j), comm_fderiv_wd g y hg k (Complex.I • bas n j),
    comm_fderiv_wd g y hg j (bas n k), comm_fderiv_wd g y hg j (Complex.I • bas n k),
    S (bas n k) (bas n j), S (bas n k) (Complex.I • bas n j),
    S (Complex.I • bas n k) (bas n j), S (Complex.I • bas n k) (Complex.I • bas n j)]
  ring
end ReciprocityTheory.L2DbarEstimates
