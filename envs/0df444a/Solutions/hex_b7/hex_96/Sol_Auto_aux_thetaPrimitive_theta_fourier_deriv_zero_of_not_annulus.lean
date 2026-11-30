-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_theta_fourier_deriv_zero_of_not_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:03:08.779936+00:00
-- url     : https://prove2.me/submissions/6c778c08-11af-4977-9906-2116928f139c

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus) :
    deriv (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.theta b x : ℂ))) xi = 0 := by
  let F : ℝ → ℂ := FourierTransform.fourier
    (fun x : ℝ => (windowBasedBumpFunctions.theta b x : ℂ))
  have hsupp : Function.support F ⊆ aux_frequencyAnnulus := by
    simpa [F] using (bumpBasic b).1
  have htsupp : tsupport F ⊆ aux_frequencyAnnulus :=
    closure_minimal hsupp (by
      change IsClosed (Set.Icc (-1 : ℝ) (-(1 / 4)) ∪ Set.Icc (1 / 4) 1)
      exact isClosed_Icc.union isClosed_Icc)
  have hnot : xi ∉ tsupport F := fun hx => hxi (htsupp hx)
  simpa [F] using (deriv_of_notMem_tsupport hnot)
end Auto
