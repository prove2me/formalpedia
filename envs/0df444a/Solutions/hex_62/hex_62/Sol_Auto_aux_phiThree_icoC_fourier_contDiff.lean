-- Prove2me | solution 1 for Auto.aux_phiThree.icoC_fourier_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:58:41.446894+00:00
-- url     : https://prove2.me/submissions/b75fa053-a543-40df-af22-9651df910e2e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_20.hex_fe.Thm_Auto_aux_phiThree_icoC_moment_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (q : ℕ) :
    ContDiff ℝ q (FourierTransform.fourier icoC) := by
  apply Real.contDiff_fourier (N := q)
  intro j hj
  simpa only [Real.norm_eq_abs] using
    (show Integrable (fun x : ℝ => |x| ^ j * ‖icoC x‖) from
      (by simpa only [norm_smul, Real.norm_eq_abs, abs_pow] using
        (icoC_moment_integrable j).norm))
end Auto.aux_phiThree
