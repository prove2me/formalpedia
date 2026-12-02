-- Prove2me | solution 1 for Besicovitch.redRootEdgeBlueTrianglePacking_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:14.00717+00:00
-- url     : https://prove2.me/submissions/b0551c0c-dd75-4597-a974-1085455f00be

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) (redLabel : SixPointLabel)
    (hredLabel : redLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist hR_one hx_zero hx_R
      hblueLeft hblueRight).totalRadius = R +
      (dist (configuration .blue .root) (configuration .blue .left) +
        dist (configuration .blue .root) (configuration .blue .right) +
          dist (configuration .blue .left) (configuration .blue .right)) / 2 := by
  let packing := redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist
    hR_one hx_zero hx_R hblueLeft hblueRight
  let value : SixPointIndex → ℝ
    | (.red, .root) => x
    | (.red, label) => if label = redLabel then R - x else 0
    | (.blue, label) => canonicalTriangleRadius (configuration .blue .root)
        (configuration .blue .left) (configuration .blue .right) label
  rw [SixPointPacking.totalRadius]
  calc
    _ = ∑ i ∈ packing.support.attach, value i := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨color, label⟩, hi⟩ -
      cases color <;> cases label <;>
        simp [redRootEdgeBlueTrianglePacking, value] at hi ⊢ <;> simp_all
    _ = ∑ i ∈ packing.support, value i := Finset.sum_attach _ _
    _ = _ := by
      cases redLabel
      · exact (hredLabel rfl).elim
      · simp [packing, redRootEdgeBlueTrianglePacking, value, canonicalTriangleRadius]
        ring
      · simp [packing, redRootEdgeBlueTrianglePacking, value, canonicalTriangleRadius]
        ring
end Besicovitch
