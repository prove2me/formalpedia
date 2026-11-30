-- Prove2me | solution 1 for Auto.aux_singlyCancellativeA2_sourceCorner_eq_AProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:53:50.131988+00:00
-- url     : https://prove2.me/submissions/13f6403a-3e06-42bf-b451-b61b1bebbde8

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_eb.hex_7c.Thm_Auto_aux_singlyCancellativeAProduct_normalize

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
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (p : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) p =
      aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
        (p.1.1.1.1, p.1.1.2.1) p.1.1.1.2 (aux_oldPrismTail k d p.1.2) *
      aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
        (p.1.1.1.1, p.1.1.2.1) p.1.1.2.2 (aux_oldPrismTail k d p.1.2) := by
  rcases p with ⟨⟨⟨a0, a1⟩, x⟩, t⟩
  rcases a0 with ⟨y0, r0⟩
  rcases a1 with ⟨y1, r1⟩
  unfold aux_singlyCancellativeA2SourceCornerProduct
  rw [← aux_singlyCancellativeAProduct_normalize k d hk F (y0, y1) r0 x,
    ← aux_singlyCancellativeAProduct_normalize k d hk F (y0, y1) r1 x]
end Auto
