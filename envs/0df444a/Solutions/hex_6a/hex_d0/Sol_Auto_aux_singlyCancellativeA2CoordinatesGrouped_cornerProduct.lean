-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2CoordinatesGrouped_cornerProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:27:30.103415+00:00
-- url     : https://prove2.me/submissions/ab374155-de86-4901-9d61-3f1a8c08b05c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_22.hex_53.Thm_Auto_aux_singlyCancellative_a2CornerProduct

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
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ)
    (p : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2TargetCornerProduct k d F
      (aux_singlyCancellativeA2CoordinatesGrouped k d p) =
      aux_singlyCancellativeA2SourceCornerProduct k d hk F p := by
  rcases p with ⟨⟨⟨a0, a1⟩, x⟩, t⟩
  rcases a0 with ⟨y0, r0⟩
  rcases a1 with ⟨y1, r1⟩
  simpa [aux_singlyCancellativeA2TargetCornerProduct,
    aux_singlyCancellativeA2SourceCornerProduct,
    aux_singlyCancellativeA2CoordinatesGrouped] using
    aux_singlyCancellative_a2CornerProduct k d hk F (y0, y1) r0 r1 x
end Auto
