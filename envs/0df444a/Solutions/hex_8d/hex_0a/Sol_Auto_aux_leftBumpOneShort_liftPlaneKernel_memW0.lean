-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_liftPlaneKernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:24.752136+00:00
-- url     : https://prove2.me/submissions/8dfbf362-af0b-4379-8ba4-0d9792e0a3cb

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (M : RealPlane → ℝ) (hM : MemW0 M) :
    MemW0 (aux_liftPlaneKernel M) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector 1 × RealVector 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure RealPlane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let e : (RealVector 1 × RealVector 1) ≃L[ℝ] RealPlane :=
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).prodCongr
      (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))
  have hcomp : MemW0 (M ∘ e) := aux_memW0_comp_continuousLinearEquiv hM e
  convert hcomp using 1
  funext x
  rfl
end Auto
