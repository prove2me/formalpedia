-- Prove2me | solution 1 for Auto.aux_reductionBase_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:35.669127+00:00
-- url     : https://prove2.me/submissions/c44bafd2-c766-466c-8958-e5fe621b2b5a

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_bf.hex_79.Thm_Auto_nReduction
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (j : ℤ) :
    MemW0 (aux_reductionBase n D h j) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector 1 × RealVector 1)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure RealPlane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hN : MemW0 (fun v : RealPlane => |reductionNKernel n D h j v|) :=
    aux_memW0_abs (nReduction hn D h j).1
  have hcomp : MemW0 ((fun v : RealPlane => |reductionNKernel n D h j v|) ∘
      aux_reductionBasePlaneEquiv) :=
    aux_memW0_comp_continuousLinearEquiv hN aux_reductionBasePlaneEquiv
  convert hcomp using 1
  funext x
  rfl
end Auto
