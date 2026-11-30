-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2_raw_coordinate_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:17:53.327361+00:00
-- url     : https://prove2.me/submissions/e86a8c52-dbb5-4b7d-a87d-aefe86360250

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_2b.hex_1f.Thm_Auto_aux_singlyCancellativeA2_integral_cornerProduct
public import Theorems.hex_66.hex_0d.Thm_Auto_aux_singlyCancellativeA2_kernelFactor_comp_coordinates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) (hk : 1 ≤ k)
    (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ) :
    (∫ p : aux_singlyCancellativeA2GroupedSource k d,
      aux_singlyCancellativeA2SourceKernelFactor k d rho phi p *
        aux_singlyCancellativeA2SourceCornerProduct k d hk F p) =
      ∫ z : aux_singlyCancellativeA2Target k d,
        aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
          aux_singlyCancellativeA2TargetCornerProduct k d F z := by
  calc
    (∫ p : aux_singlyCancellativeA2GroupedSource k d,
        aux_singlyCancellativeA2SourceKernelFactor k d rho phi p *
          aux_singlyCancellativeA2SourceCornerProduct k d hk F p) =
        ∫ p : aux_singlyCancellativeA2GroupedSource k d,
          aux_singlyCancellativeA2TargetKernelFactor k d rho phi
            (aux_singlyCancellativeA2CoordinatesGrouped k d p) *
            aux_singlyCancellativeA2SourceCornerProduct k d hk F p := by
          apply integral_congr_ae
          filter_upwards [] with p
          rw [aux_singlyCancellativeA2_kernelFactor_comp_coordinates]
    _ = ∫ z : aux_singlyCancellativeA2Target k d,
          aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
            aux_singlyCancellativeA2TargetCornerProduct k d F z :=
      aux_singlyCancellativeA2_integral_cornerProduct k d hk F
        (aux_singlyCancellativeA2TargetKernelFactor k d rho phi)
end Auto
