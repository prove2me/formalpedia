-- Prove2me | solution 1 for Auto.aux_memW0_singlyCancellativeLiftSummand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:23:08.065127+00:00
-- url     : https://prove2.me/submissions/b10cc65d-b49e-43a3-9923-b069ac732d1a

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar
public import Theorems.hex_54.hex_07.Thm_Auto_aux_singlyCancellativeLiftShear_apply
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod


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
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun u : RealVector (k + 1) × ℝ => ∫ q : ℝ,
      |rho (fun i => u.1 i.castSucc, u.2 - q)| *
        phi (u.1 (Fin.last k) + q) * phi q) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (((RealVector k × ℝ) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector (k + 1) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let R : KKernel k := fun v => |rho v|
  have hR : MemW0 R := by
    simpa [R] using aux_memW0_abs hrho
  let G : ((RealVector k × ℝ) × ℝ) → ℝ := fun p => R p.1 * phi p.2
  have hG : MemW0 G := by
    simpa [G] using hR.aux_mul_prod hphi
  let H : (((RealVector k × ℝ) × ℝ) × ℝ) → ℝ := fun p => G p.1 * phi p.2
  have hH : MemW0 H := by
    simpa [H] using hG.aux_mul_prod hphi
  have hHs : MemW0 (H ∘ aux_singlyCancellativeLiftShear k) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_singlyCancellativeLiftShear k)
  have hI := aux_memW0_integral_slice_of_addHaar hHs
  simpa [H, G, R, Function.comp_def, aux_singlyCancellativeLiftShear_apply] using hI
end Auto
