-- Prove2me | solution 1 for Besicovitch.blueRootEdgeRedTrianglePacking_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:15.926151+00:00
-- url     : https://prove2.me/submissions/e4472776-b953-4268-941f-73a1a0d94e91

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter
public import Theorems.hex_e0.hex_59.Thm_Besicovitch_canonicalTriangleRadius_left_add_right
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
public import Theorems.hex_d2.hex_e4.Thm_Besicovitch_le_triangleMaximum
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates


section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
private theorem same_color_pair_le_twice_bound {configuration : SixPointConfiguration E}
    (packing : SixPointPacking configuration) (i j : packing.support)
    (hcolor : i.1.1 = j.1.1) {bound : ℝ} (hbound : 1 ≤ bound)
    (hdist : dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤ bound) :
    dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
      packing.radius i + packing.radius j ≤ 2 * bound := by
  by_cases hij : i = j
  · subst j
    simp only [dist_self, zero_add]
    nlinarith [(packing.radius i).property.2]
  · nlinarith [packing.same_color_disjoint i j hij hcolor]
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) (blueLabel : SixPointLabel)
    (hblueLabel : blueLabel ≠ .root) {R L x : ℝ}
    (hRdist : dist (configuration .blue .root) (configuration .blue blueLabel) = R)
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hR_one : R ≤ 1) (hL : 1 ≤ L) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueRootEdgeRedTrianglePacking configuration blueLabel hblueLabel hRdist hR_one hx_zero hx_R
      hredLeft hredRight).virtualDiameter =
      rootEdgeSplitDiameter R L x (blueRootRedTriangleReach configuration)
        (blueChildRedTriangleReach configuration blueLabel) := by
  let packing := blueRootEdgeRedTrianglePacking configuration blueLabel hblueLabel hRdist
    hR_one hx_zero hx_R hredLeft hredRight
  let target := rootEdgeSplitDiameter R L x (blueRootRedTriangleReach configuration)
    (blueChildRedTriangleReach configuration blueLabel)
  have hblueDist (leftLabel rightLabel : SixPointLabel)
      (hleft : (.blue, leftLabel) ∈ packing.support)
      (hright : (.blue, rightLabel) ∈ packing.support) :
      dist (configuration .blue leftLabel) (configuration .blue rightLabel) ≤ L := by
    have hleft' : leftLabel = .root ∨ leftLabel = blueLabel := by
      simpa [packing, blueRootEdgeRedTrianglePacking] using hleft
    have hright' : rightLabel = .root ∨ rightLabel = blueLabel := by
      simpa [packing, blueRootEdgeRedTrianglePacking] using hright
    rcases hleft' with hleft' | hleft' <;> rcases hright' with hright' | hright'
    · subst leftLabel
      subst rightLabel
      simpa using (show (0 : ℝ) ≤ L by linarith)
    · subst leftLabel
      subst rightLabel
      linarith
    · subst leftLabel
      subst rightLabel
      rw [dist_comm]
      linarith
    · subst leftLabel
      subst rightLabel
      simpa using (show (0 : ℝ) ≤ L by linarith)
  have hredDist (leftLabel rightLabel : SixPointLabel) :
      dist (configuration .red leftLabel) (configuration .red rightLabel) ≤ L := by
    cases leftLabel <;> cases rightLabel
    · simpa using (show (0 : ℝ) ≤ L by linarith)
    · exact hredLeft.trans hL
    · exact hredRight.trans hL
    · simpa [dist_comm] using hredLeft.trans hL
    · simpa using (show (0 : ℝ) ≤ L by linarith)
    · rw [hLdist]
    · simpa [dist_comm] using hredRight.trans hL
    · rw [dist_comm, hLdist]
    · simpa using (show (0 : ℝ) ≤ L by linarith)
  have htwoL : 2 * L ≤ target := le_max_left _ _
  have hcrossRoot :
      x + triangleMaximum (blueRootRedTriangleReach configuration) ≤ target :=
    le_max_of_le_right (le_max_left _ _)
  have hcrossChild :
      R - x + triangleMaximum (blueChildRedTriangleReach configuration blueLabel) ≤ target :=
    le_max_of_le_right (le_max_right _ _)
  have hrootRadius (hmem : (.blue, .root) ∈ packing.support) :
      (packing.radius ⟨(.blue, .root), hmem⟩ : ℝ) = x := by rfl
  have hchildRadius (hmem : (.blue, blueLabel) ∈ packing.support) :
      (packing.radius ⟨(.blue, blueLabel), hmem⟩ : ℝ) = R - x := by
    simp [packing, blueRootEdgeRedTrianglePacking, hblueLabel]
  have hredRadius (label : SixPointLabel) (hmem : (.red, label) ∈ packing.support) :
      (packing.radius ⟨(.red, label), hmem⟩ : ℝ) =
        canonicalTriangleRadius (configuration .red .root) (configuration .red .left)
          (configuration .red .right) label := by
    cases label <;> rfl
  have hpair (i j : packing.support) :
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
        packing.radius i + packing.radius j ≤ target := by
    rcases i with ⟨⟨leftColor, leftLabel⟩, hleft⟩
    rcases j with ⟨⟨rightColor, rightLabel⟩, hright⟩
    cases leftColor <;> cases rightColor
    · exact (same_color_pair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hL
        (hredDist leftLabel rightLabel)).trans htwoL
    · have hlabel : rightLabel = .root ∨ rightLabel = blueLabel := by
        simpa [packing, blueRootEdgeRedTrianglePacking] using hright
      rcases hlabel with hlabel | hlabel
      · subst rightLabel
        rw [hredRadius leftLabel hleft, hrootRadius hright, dist_comm]
        have hreach := le_triangleMaximum (blueRootRedTriangleReach configuration) leftLabel
        simp only [blueRootRedTriangleReach] at hreach
        nlinarith
      · subst rightLabel
        rw [hredRadius leftLabel hleft, hchildRadius hright, dist_comm]
        have hreach :=
          le_triangleMaximum (blueChildRedTriangleReach configuration blueLabel) leftLabel
        simp only [blueChildRedTriangleReach] at hreach
        nlinarith
    · have hlabel : leftLabel = .root ∨ leftLabel = blueLabel := by
        simpa [packing, blueRootEdgeRedTrianglePacking] using hleft
      rcases hlabel with hlabel | hlabel
      · subst leftLabel
        rw [hrootRadius hleft, hredRadius rightLabel hright]
        have hreach := le_triangleMaximum (blueRootRedTriangleReach configuration) rightLabel
        simp only [blueRootRedTriangleReach] at hreach
        nlinarith
      · subst leftLabel
        rw [hchildRadius hleft, hredRadius rightLabel hright]
        have hreach :=
          le_triangleMaximum (blueChildRedTriangleReach configuration blueLabel) rightLabel
        simp only [blueChildRedTriangleReach] at hreach
        nlinarith
    · exact (same_color_pair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hL
        (hblueDist leftLabel rightLabel hleft hright)).trans htwoL
  apply le_antisymm
  · unfold SixPointPacking.virtualDiameter
    apply Finset.sup'_le
    intro i hi
    apply Finset.sup'_le
    intro j hj
    exact hpair i j
  · let blueRoot : packing.support := ⟨(.blue, .root), by
      simp [packing, blueRootEdgeRedTrianglePacking]⟩
    let blueChild : packing.support := ⟨(.blue, blueLabel), by
      simp [packing, blueRootEdgeRedTrianglePacking]⟩
    let redLeft : packing.support := ⟨(.red, .left), by
      simp [packing, blueRootEdgeRedTrianglePacking]⟩
    let redRight : packing.support := ⟨(.red, .right), by
      simp [packing, blueRootEdgeRedTrianglePacking]⟩
    have hdiameterL : 2 * L ≤ packing.virtualDiameter := by
      have hpairL := packing.pair_le_virtualDiameter redLeft redRight
      rw [hredRadius .left redLeft.property, hredRadius .right redRight.property,
        hLdist] at hpairL
      nlinarith [canonicalTriangleRadius_left_add_right (configuration .red .root)
        (configuration .red .left) (configuration .red .right)]
    have hrootPoint (label : SixPointLabel) :
        blueRootRedTriangleReach configuration label + x ≤ packing.virtualDiameter := by
      let red : packing.support := ⟨(.red, label), by
        cases label <;> simp [packing, blueRootEdgeRedTrianglePacking]⟩
      have hpairRoot := packing.pair_le_virtualDiameter blueRoot red
      rw [hrootRadius blueRoot.property, hredRadius label red.property] at hpairRoot
      simp only [blueRootRedTriangleReach]
      linarith
    have hchildPoint (label : SixPointLabel) :
        blueChildRedTriangleReach configuration blueLabel label + (R - x) ≤
          packing.virtualDiameter := by
      let red : packing.support := ⟨(.red, label), by
        cases label <;> simp [packing, blueRootEdgeRedTrianglePacking]⟩
      have hpairChild := packing.pair_le_virtualDiameter blueChild red
      rw [hchildRadius blueChild.property, hredRadius label red.property] at hpairChild
      simp only [blueChildRedTriangleReach]
      linarith
    have hdiameterRoot :
        x + triangleMaximum (blueRootRedTriangleReach configuration) ≤
          packing.virtualDiameter := by
      simp only [triangleMaximum, add_max, max_le_iff]
      exact ⟨by nlinarith [hrootPoint .root], by nlinarith [hrootPoint .left],
        by nlinarith [hrootPoint .right]⟩
    have hdiameterChild :
        R - x + triangleMaximum (blueChildRedTriangleReach configuration blueLabel) ≤
          packing.virtualDiameter := by
      rw [show R - x + triangleMaximum (blueChildRedTriangleReach configuration blueLabel) =
        triangleMaximum (blueChildRedTriangleReach configuration blueLabel) + (R - x) by ring]
      simp only [triangleMaximum, max_add, max_le_iff]
      exact ⟨hchildPoint .root, hchildPoint .left, hchildPoint .right⟩
    simp only [rootEdgeSplitDiameter, rootEdgeCrossMaximum, max_le_iff]
    exact ⟨hdiameterL, hdiameterRoot, hdiameterChild⟩
end Besicovitch
