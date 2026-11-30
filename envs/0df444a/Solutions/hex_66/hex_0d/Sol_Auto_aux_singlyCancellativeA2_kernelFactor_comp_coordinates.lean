-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2_kernelFactor_comp_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:59.477747+00:00
-- url     : https://prove2.me/submissions/87c49f9b-deae-43c5-858c-17b08c01a31d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_f0.hex_0b.Thm_Auto_aux_singlyCancellativeA2CoordinatesGrouped_apply
public import Theorems.hex_e1.hex_f1.Thm_Auto_aux_coordinateSum_lastCases

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ)
    (rho : KKernel k) (phi : ℝ → ℝ)
    (p : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2TargetKernelFactor k d rho phi
      (aux_singlyCancellativeA2CoordinatesGrouped k d p) =
        aux_singlyCancellativeA2SourceKernelFactor k d rho phi p := by
  rcases p with ⟨⟨⟨a0, a1⟩, x⟩, t⟩
  rcases a0 with ⟨y0, r0⟩
  rcases a1 with ⟨y1, r1⟩
  simp only [aux_singlyCancellativeA2TargetKernelFactor,
    aux_singlyCancellativeA2SourceKernelFactor,
    aux_singlyCancellativeA2CoordinatesGrouped_apply]
  rw [aux_coordinateSum_lastCases]
  let Y0 : RealVector (k + 1) :=
    Fin.lastCases (n := k) (motive := fun _ => ℝ) r0 (fun l => y0 l)
  let Y1 : RealVector (k + 1) :=
    Fin.lastCases (n := k) (motive := fun _ => ℝ) r1 (fun l => y1 l)
  have hvec :
      (fun i : Fin k => ((Y1 - Y0) i.castSucc)) =
        y1 - y0 := by
    funext i
    simp [Y0, Y1]
  have hscalar : coordinateSum y0 + r0 + coordinateSum x - (r0 - t) =
      coordinateSum y0 + t + coordinateSum x := by ring
  have hlast :
      (Y1 - Y0) (Fin.last k) + (r0 - t) = r1 - t := by simp [Y0, Y1]
  change
    |rho (fun i => (Y1 - Y0) i.castSucc,
        coordinateSum y0 + r0 + coordinateSum x - (r0 - t))| *
      phi ((Y1 - Y0) (Fin.last k) + (r0 - t)) * phi (r0 - t) = _
  rw [hvec, hscalar, hlast]
  ring
end Auto
