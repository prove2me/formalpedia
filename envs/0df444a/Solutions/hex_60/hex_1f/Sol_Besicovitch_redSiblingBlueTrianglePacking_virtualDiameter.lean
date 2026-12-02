-- Prove2me | solution 1 for Besicovitch.redSiblingBlueTrianglePacking_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:36.65805+00:00
-- url     : https://prove2.me/submissions/efbe2675-043e-44b8-97b7-aac0b36f4bbe

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Theorems.hex_d2.hex_e4.Thm_Besicovitch_le_triangleMaximum
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter
public import Theorems.hex_e0.hex_59.Thm_Besicovitch_canonicalTriangleRadius_left_add_right

section
@[expose] public section
noncomputable section
namespace Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
private theorem sameColorPair_le_twice_bound {configuration : SixPointConfiguration E}
    (packing : SixPointPacking configuration) (i j : packing.support) (hcolor : i.1.1 = j.1.1)
    {bound : ℝ} (hbound : 1 ≤ bound)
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
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) {L M x : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper hblueLeft
      hblueRight).virtualDiameter =
      siblingTriangleSplitDiameter L M x
        (redSiblingBlueTriangleReach configuration .left)
        (redSiblingBlueTriangleReach configuration .right) := by
  let packing := redSiblingBlueTrianglePacking configuration hLdist hL hx_lower hx_upper
    hblueLeft hblueRight
  let target := siblingTriangleSplitDiameter L M x
    (redSiblingBlueTriangleReach configuration .left)
    (redSiblingBlueTriangleReach configuration .right)
  have hredDist (leftLabel rightLabel : SixPointLabel)
      (hleft : (.red, leftLabel) ∈ packing.support)
      (hright : (.red, rightLabel) ∈ packing.support) :
      dist (configuration .red leftLabel) (configuration .red rightLabel) ≤ L := by
    cases leftLabel <;> cases rightLabel
    all_goals simp [packing, redSiblingBlueTrianglePacking] at hleft hright
    · simp
      linarith
    · rw [hLdist]
    · rw [dist_comm, hLdist]
    · simp
      linarith
  have hblueDist (leftLabel rightLabel : SixPointLabel) :
      dist (configuration .blue leftLabel) (configuration .blue rightLabel) ≤ M := by
    cases leftLabel <;> cases rightLabel
    · simp
      linarith
    · exact hblueLeft.trans hM
    · exact hblueRight.trans hM
    · simpa [dist_comm] using hblueLeft.trans hM
    · simp
      linarith
    · rw [hMdist]
    · simpa [dist_comm] using hblueRight.trans hM
    · rw [dist_comm, hMdist]
    · simp
      linarith
  have htwoL : 2 * L ≤ target := by
    exact le_max_left _ _
  have htwoM : 2 * M ≤ target := by
    exact le_max_of_le_right (le_max_left _ _)
  have hcrossLeft :
      x + triangleMaximum (redSiblingBlueTriangleReach configuration .left) ≤ target := by
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hcrossRight :
      L - x + triangleMaximum (redSiblingBlueTriangleReach configuration .right) ≤ target := by
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hredLeftRadius (hmem : (.red, .left) ∈ packing.support) :
      (packing.radius ⟨(.red, .left), hmem⟩ : ℝ) = x := by
    rfl
  have hredRightRadius (hmem : (.red, .right) ∈ packing.support) :
      (packing.radius ⟨(.red, .right), hmem⟩ : ℝ) = L - x := by
    rfl
  have hblueRadius (label : SixPointLabel) (hmem : (.blue, label) ∈ packing.support) :
      (packing.radius ⟨(.blue, label), hmem⟩ : ℝ) =
        canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
          (configuration .blue .right) label := by
    cases label <;> rfl
  have hpair (i j : packing.support) :
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
        packing.radius i + packing.radius j ≤ target := by
    rcases i with ⟨⟨leftColor, leftLabel⟩, hleft⟩
    rcases j with ⟨⟨rightColor, rightLabel⟩, hright⟩
    cases leftColor <;> cases rightColor
    · exact (sameColorPair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hL
        (hredDist leftLabel rightLabel hleft hright)).trans htwoL
    · cases leftLabel
      · simp [packing, redSiblingBlueTrianglePacking] at hleft
      · rw [hredLeftRadius hleft, hblueRadius rightLabel hright]
        have hreach := le_triangleMaximum
          (redSiblingBlueTriangleReach configuration .left) rightLabel
        simp only [redSiblingBlueTriangleReach] at hreach
        nlinarith
      · rw [hredRightRadius hleft, hblueRadius rightLabel hright]
        have hreach := le_triangleMaximum
          (redSiblingBlueTriangleReach configuration .right) rightLabel
        simp only [redSiblingBlueTriangleReach] at hreach
        nlinarith
    · cases rightLabel
      · simp [packing, redSiblingBlueTrianglePacking] at hright
      · rw [hblueRadius leftLabel hleft, hredLeftRadius hright, dist_comm]
        have hreach := le_triangleMaximum
          (redSiblingBlueTriangleReach configuration .left) leftLabel
        simp only [redSiblingBlueTriangleReach] at hreach
        nlinarith
      · rw [hblueRadius leftLabel hleft, hredRightRadius hright, dist_comm]
        have hreach := le_triangleMaximum
          (redSiblingBlueTriangleReach configuration .right) leftLabel
        simp only [redSiblingBlueTriangleReach] at hreach
        nlinarith
    · exact (sameColorPair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hM
        (hblueDist leftLabel rightLabel)).trans htwoM
  apply le_antisymm
  · unfold SixPointPacking.virtualDiameter
    apply Finset.sup'_le
    intro i hi
    apply Finset.sup'_le
    intro j hj
    exact hpair i j
  · let redLeft : packing.support := ⟨(.red, .left), by
      simp [packing, redSiblingBlueTrianglePacking]⟩
    let redRight : packing.support := ⟨(.red, .right), by
      simp [packing, redSiblingBlueTrianglePacking]⟩
    let blueLeft : packing.support := ⟨(.blue, .left), by
      simp [packing, redSiblingBlueTrianglePacking]⟩
    let blueRight : packing.support := ⟨(.blue, .right), by
      simp [packing, redSiblingBlueTrianglePacking]⟩
    have hdiameterL : 2 * L ≤ packing.virtualDiameter := by
      have hpairL := packing.pair_le_virtualDiameter redLeft redRight
      rw [hredLeftRadius redLeft.property, hredRightRadius redRight.property,
        hLdist] at hpairL
      linarith
    have hdiameterM : 2 * M ≤ packing.virtualDiameter := by
      have hpairM := packing.pair_le_virtualDiameter blueLeft blueRight
      rw [hblueRadius .left blueLeft.property, hblueRadius .right blueRight.property,
        hMdist] at hpairM
      nlinarith [canonicalTriangleRadius_left_add_right (configuration .blue .root)
        (configuration .blue .left) (configuration .blue .right)]
    have hleftPoint (label : SixPointLabel) :
        redSiblingBlueTriangleReach configuration .left label + x ≤
          packing.virtualDiameter := by
      let blue : packing.support := ⟨(.blue, label), by
        cases label <;> simp [packing, redSiblingBlueTrianglePacking]⟩
      have hpairLeft := packing.pair_le_virtualDiameter redLeft blue
      rw [hredLeftRadius redLeft.property, hblueRadius label blue.property] at hpairLeft
      simp only [redSiblingBlueTriangleReach]
      linarith
    have hrightPoint (label : SixPointLabel) :
        redSiblingBlueTriangleReach configuration .right label + (L - x) ≤
          packing.virtualDiameter := by
      let blue : packing.support := ⟨(.blue, label), by
        cases label <;> simp [packing, redSiblingBlueTrianglePacking]⟩
      have hpairRight := packing.pair_le_virtualDiameter redRight blue
      rw [hredRightRadius redRight.property, hblueRadius label blue.property] at hpairRight
      simp only [redSiblingBlueTriangleReach]
      linarith
    have hdiameterLeft :
        x + triangleMaximum (redSiblingBlueTriangleReach configuration .left) ≤
          packing.virtualDiameter := by
      simp only [triangleMaximum, add_max, max_le_iff]
      exact ⟨by nlinarith [hleftPoint .root], by nlinarith [hleftPoint .left],
        by nlinarith [hleftPoint .right]⟩
    have hdiameterRight :
        L - x + triangleMaximum (redSiblingBlueTriangleReach configuration .right) ≤
          packing.virtualDiameter := by
      rw [show L - x + triangleMaximum (redSiblingBlueTriangleReach configuration .right) =
        triangleMaximum (redSiblingBlueTriangleReach configuration .right) + (L - x) by ring]
      simp only [triangleMaximum, max_add, max_le_iff]
      exact ⟨hrightPoint .root, hrightPoint .left, hrightPoint .right⟩
    simp only [siblingTriangleSplitDiameter, max_le_iff]
    exact ⟨hdiameterL, hdiameterM, hdiameterLeft, hdiameterRight⟩
end Besicovitch
