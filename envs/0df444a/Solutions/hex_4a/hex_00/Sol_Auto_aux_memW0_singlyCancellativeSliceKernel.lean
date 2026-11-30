-- Prove2me | solution 1 for Auto.aux_memW0_singlyCancellativeSliceKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:02.208406+00:00
-- url     : https://prove2.me/submissions/a683b0cc-d736-485a-bc3a-2f20998bec93

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) :
    MemW0 (aux_singlyCancellativeSliceKernel k rho) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  change MemW0 (fun u : RealVector k => ∫ q : ℝ, |rho (u, q)|)
  exact aux_memW0_integral_slice_of_addHaar (aux_memW0_abs hrho)
end Auto
