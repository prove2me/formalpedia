-- Prove2me | solution 1 for Auto.mToK_integrand_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:52:19.054047+00:00
-- url     : https://prove2.me/submissions/435ededa-a254-4ef6-b857-ceb6407f2aa7

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_f3.hex_6b.Thm_Auto_MemW0_aux_memW0_slice_of_addHaar
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) (M : MKernel k)
    (hM : MemW0 M) (z : RealVector k × ℝ) :
    MemW0 (fun p : RealVector (k - 1) => M (mToKPoint k hk z p)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k - 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k - 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × RealVector k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector k × ℝ) × RealVector (k - 1))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let G : ((RealVector k × ℝ) × RealVector (k - 1)) → ℝ :=
    M ∘ aux_mToKContinuousLinearEquiv k hk
  have hG : MemW0 G := aux_memW0_comp_continuousLinearEquiv hM
    (aux_mToKContinuousLinearEquiv k hk)
  have hs := hG.aux_memW0_slice_of_addHaar z
  change MemW0 (fun p : RealVector (k - 1) => M (mToKPoint k hk z p)) at hs
  exact hs
end Auto
