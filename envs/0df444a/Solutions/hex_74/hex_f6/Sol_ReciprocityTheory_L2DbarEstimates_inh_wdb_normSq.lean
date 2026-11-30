-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.inh_wdb_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:13:52.12554+00:00
-- url     : https://prove2.me/submissions/5539d7f9-ec2c-41dc-97bb-1b48f3b04d7c

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Theorems.hex_6e.hex_14.Thm_ReciprocityTheory_L2DbarEstimates_inh_hasFDerivAt_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
theorem _root_.solution (n : ℕ) (k : Fin n) :
    wdb n k (fun y : V n => ((‖y‖ ^ 2 : ℝ) : ℂ)) = fun y => y k := by
  funext y
  unfold wdb
  rw [(inh_hasFDerivAt_normSq n y).fderiv]
  have hr : ∀ v : V n, (inner ℝ y v : ℝ) = (inner ℂ y v).re := fun v => by
    simp [PiLp.inner_apply, Complex.re_sum]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, bas, hr, EuclideanSpace.inner_single_right,
    inner_smul_right, nsmul_eq_mul]
  apply Complex.ext <;> simp
end ReciprocityTheory.L2DbarEstimates
