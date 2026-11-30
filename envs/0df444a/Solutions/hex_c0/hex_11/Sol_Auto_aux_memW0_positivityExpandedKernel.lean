-- Prove2me | solution 1 for Auto.aux_memW0_positivityExpandedKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:18:19.438429+00:00
-- url     : https://prove2.me/submissions/bb1caa0f-107d-43ee-9231-85c80384d85c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_01.hex_ba.Thm_Auto_aux_positivityKernelShear_apply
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
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1)) :
    MemW0 (aux_positivityExpandedKernel k rho phi i) := by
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
  let G : ((RealVector k × ℝ) × ℝ) → ℝ := fun p => rho p.1 * phi p.2
  have hG : MemW0 G := by
    simpa [G] using hrho.aux_mul_prod hphi
  let H : (((RealVector k × ℝ) × ℝ) × ℝ) → ℝ := fun p => G p.1 * phi p.2
  have hH : MemW0 H := by
    simpa [H] using hG.aux_mul_prod hphi
  have hHs : MemW0 (H ∘ aux_positivityKernelShear k i) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_positivityKernelShear k i)
  have hEq : aux_positivityExpandedKernel k rho phi i =
      H ∘ aux_positivityKernelShear k i := by
    funext p
    rcases p with ⟨u, q⟩
    simp [aux_positivityExpandedKernel, H, G,
      aux_positivityKernelShear_apply]
  rw [hEq]
  exact hHs
end Auto
