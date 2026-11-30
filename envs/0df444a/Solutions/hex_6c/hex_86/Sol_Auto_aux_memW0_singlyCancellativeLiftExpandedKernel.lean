-- Prove2me | solution 1 for Auto.aux_memW0_singlyCancellativeLiftExpandedKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:22:59.377697+00:00
-- url     : https://prove2.me/submissions/6f6212e2-48cc-4cd4-8551-338766d65331

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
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
    MemW0 (aux_singlyCancellativeLiftExpandedKernel k rho phi) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1))) :=
    isAddHaarMeasure_volume_pi (Fin (k + 1))
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector (k + 1) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure ((RealVector k × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure (((RealVector k × ℝ) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure
      (volume : Measure ((RealVector (k + 1) × ℝ) × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let R : ((RealVector k × ℝ) × ℝ) → ℝ := fun p =>
    |rho p.1| * phi p.2
  have hR : MemW0 R := by
    simpa [R] using (aux_memW0_abs hrho).aux_mul_prod hphi
  let G : (((RealVector k × ℝ) × ℝ) × ℝ) → ℝ := fun p =>
    R p.1 * phi p.2
  have hG : MemW0 G := by
    simpa [G] using hR.aux_mul_prod hphi
  let H : (((RealVector k × ℝ) × ℝ) × ℝ) → ℝ := fun p =>
    |rho p.1.1| * phi p.1.2 * phi p.2
  have hH : MemW0 H := by
    simpa [H, G, R, mul_assoc] using hG
  have hHs : MemW0 (H ∘ aux_singlyCancellativeLiftShear k) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_singlyCancellativeLiftShear k)
  have hEq : aux_singlyCancellativeLiftExpandedKernel k rho phi =
      H ∘ aux_singlyCancellativeLiftShear k := by
    funext p
    rcases p with ⟨u, q⟩
    simp [aux_singlyCancellativeLiftExpandedKernel, H,
      aux_singlyCancellativeLiftShear_apply]
  rw [hEq]
  exact hHs
end Auto
