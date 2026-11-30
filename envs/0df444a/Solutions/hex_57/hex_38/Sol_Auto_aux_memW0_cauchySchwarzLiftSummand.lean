-- Prove2me | solution 1 for Auto.aux_memW0_cauchySchwarzLiftSummand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:41:53.017137+00:00
-- url     : https://prove2.me/submissions/640414b7-f865-4bfc-a44e-d3505c0fcc36

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare
public import Theorems.hex_16.hex_a8.Thm_Auto_aux_cauchySchwarzLiftEquiv_apply
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : MKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun y : RealVector (k + 1) × RealVector (k + 1) =>
      |rho (fun i => y.1 i.castSucc, fun i => y.2 i.castSucc)| *
        tensorSquare phi (y.1 (Fin.last k), y.2 (Fin.last k))) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × RealVector k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × RealVector k) × (ℝ × ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector (k + 1) × RealVector (k + 1))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let R : MKernel k := fun x => |rho x|
  have hR : MemW0 R := by
    simpa [R] using aux_memW0_abs hrho
  have hPhi2 : MemW0 (tensorSquare phi) := aux_memW0_tensorSquare phi hphi
  let H : ((RealVector k × RealVector k) × (ℝ × ℝ)) → ℝ :=
    fun p => R p.1 * tensorSquare phi p.2
  have hH : MemW0 H := by
    simpa [H] using hR.aux_mul_prod hPhi2
  have hPullback : MemW0 (H ∘ aux_cauchySchwarzLiftEquiv k) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_cauchySchwarzLiftEquiv k)
  simpa [H, R, Function.comp_def, aux_cauchySchwarzLiftEquiv_apply] using hPullback
end Auto
