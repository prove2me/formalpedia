-- Prove2me | solution 1 for Besicovitch.redSiblingBlueTrianglePacking_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:26.969783+00:00
-- url     : https://prove2.me/submissions/059c9f6f-5d7a-435e-b9bd-03c7612144fc

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) {L x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper hblueLeft
      hblueRight).totalRadius = L +
      (dist (configuration .blue .root) (configuration .blue .left) +
        dist (configuration .blue .root) (configuration .blue .right) +
        dist (configuration .blue .left) (configuration .blue .right)) / 2 := by
  let packing := redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper
    hblueLeft hblueRight
  let value : SixPointIndex → ℝ
    | (.red, .root) => 0
    | (.red, .left) => x
    | (.red, .right) => L - x
    | (.blue, label) => canonicalTriangleRadius (configuration .blue .root)
        (configuration .blue .left) (configuration .blue .right) label
  rw [SixPointPacking.totalRadius]
  calc
    _ = ∑ i ∈ packing.support.attach, value i := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨color, label⟩, hi⟩ -
      cases color <;> cases label <;>
        simp [redSiblingBlueTrianglePacking, value] at hi ⊢
    _ = ∑ i ∈ packing.support, value i := Finset.sum_attach _ _
    _ = _ := by
      simp [packing, redSiblingBlueTrianglePacking, value, canonicalTriangleRadius]
      ring
end Besicovitch
