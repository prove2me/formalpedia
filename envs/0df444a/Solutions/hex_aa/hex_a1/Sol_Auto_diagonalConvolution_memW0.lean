-- Prove2me | solution 1 for Auto.diagonalConvolution_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:38:28.255246+00:00
-- url     : https://prove2.me/submissions/18bcafe3-d945-4bec-8a46-41a7bd9d90f8

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong
public import Theorems.hex_98.hex_28.Thm_Auto_aux_sub_smul_diagonalDirection

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : MKernel k) (hrho : MemW0 rho)
    (i : Fin k) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (diagonalConvolution rho i phi) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector k × RealVector k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  change MemW0 (fun y : RealVector k × RealVector k =>
    ∫ q : ℝ, rho (aux_diagonalShift y i q) * phi q)
  have h := aux_memW0_convolutionAlong rho hrho phi hphi (diagonalDirection k i)
  have hEq :
      (fun y : RealVector k × RealVector k =>
        ∫ q : ℝ, rho (y - q • diagonalDirection k i) * phi q) =
      fun y : RealVector k × RealVector k =>
        ∫ q : ℝ, rho (aux_diagonalShift y i q) * phi q := by
    funext y
    apply integral_congr_ae
    filter_upwards [] with q
    rw [aux_sub_smul_diagonalDirection]
  rw [← hEq]
  exact h
end Auto
