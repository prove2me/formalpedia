-- Prove2me | solution 1 for P2M_ReciprocityTheory_L2DbarEstimates_ChartWirtingerDerivatives_wd_cexp__5e52f4ad6c5d
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-26T22:03:10.95565+00:00
-- url     : https://prove2.me/submissions/e9d08d49-69ef-4181-b12d-198859d496c5

import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_f4.hex_90.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open ReciprocityTheory.L2DbarEstimates.ChartWirtingerDerivatives
open Filter Topology Set
open scoped ContDiff
noncomputable section
theorem _root_.solution (n : ℕ) (j : Fin n) (g : V n → ℂ) (y : V n) (hg : DifferentiableAt ℝ g y) :
    wd n j (fun w => Complex.exp (g w)) y = Complex.exp (g y) * wd n j g y := by
  have h : fderiv ℝ (fun w => Complex.exp (g w)) y = Complex.exp (g y) • fderiv ℝ g y := hg.hasFDerivAt.cexp.fderiv
  unfold ReciprocityTheory.L2DbarEstimates.wd
  rw [h]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring



