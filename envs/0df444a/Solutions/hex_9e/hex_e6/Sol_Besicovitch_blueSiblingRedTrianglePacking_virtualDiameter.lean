-- Prove2me | solution 1 for Besicovitch.blueSiblingRedTrianglePacking_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:37.245091+00:00
-- url     : https://prove2.me/submissions/3916bc3a-3a5c-4ff7-b2d1-f9a3e3f16e8a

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
    (configuration : SixPointConfiguration E) {L M y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueSiblingRedTrianglePacking configuration hMdist hM hy_lower hy_upper hredLeft
      hredRight).virtualDiameter =
      siblingTriangleSplitDiameter M L y
        (blueSiblingRedTriangleReach configuration .left)
        (blueSiblingRedTriangleReach configuration .right) := by
  let packing := blueSiblingRedTrianglePacking configuration hMdist hM hy_lower hy_upper
    hredLeft hredRight
  let target := siblingTriangleSplitDiameter M L y
    (blueSiblingRedTriangleReach configuration .left)
    (blueSiblingRedTriangleReach configuration .right)
  have hblueDist (leftLabel rightLabel : SixPointLabel)
      (hleft : (.blue, leftLabel) ∈ packing.support)
      (hright : (.blue, rightLabel) ∈ packing.support) :
      dist (configuration .blue leftLabel) (configuration .blue rightLabel) ≤ M := by
    cases leftLabel <;> cases rightLabel
    all_goals simp [packing, blueSiblingRedTrianglePacking] at hleft hright
    · simp
      linarith
    · rw [hMdist]
    · rw [dist_comm, hMdist]
    · simp
      linarith
  have hredDist (leftLabel rightLabel : SixPointLabel) :
      dist (configuration .red leftLabel) (configuration .red rightLabel) ≤ L := by
    cases leftLabel <;> cases rightLabel
    · simp
      linarith
    · exact hredLeft.trans hL
    · exact hredRight.trans hL
    · simpa [dist_comm] using hredLeft.trans hL
    · simp
      linarith
    · rw [hLdist]
    · simpa [dist_comm] using hredRight.trans hL
    · rw [dist_comm, hLdist]
    · simp
      linarith
  have htwoM : 2 * M ≤ target := le_max_left _ _
  have htwoL : 2 * L ≤ target := le_max_of_le_right (le_max_left _ _)
  have hcrossLeft :
      y + triangleMaximum (blueSiblingRedTriangleReach configuration .left) ≤ target := by
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hcrossRight :
      M - y + triangleMaximum (blueSiblingRedTriangleReach configuration .right) ≤ target := by
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hblueLeftRadius (hmem : (.blue, .left) ∈ packing.support) :
      (packing.radius ⟨(.blue, .left), hmem⟩ : ℝ) = y := by
    rfl
  have hblueRightRadius (hmem : (.blue, .right) ∈ packing.support) :
      (packing.radius ⟨(.blue, .right), hmem⟩ : ℝ) = M - y := by
    rfl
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
    · exact (sameColorPair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hL
        (hredDist leftLabel rightLabel)).trans htwoL
    · cases rightLabel
      · simp [packing, blueSiblingRedTrianglePacking] at hright
      · rw [hredRadius leftLabel hleft, hblueLeftRadius hright, dist_comm]
        have hreach := le_triangleMaximum
          (blueSiblingRedTriangleReach configuration .left) leftLabel
        simp only [blueSiblingRedTriangleReach] at hreach
        nlinarith
      · rw [hredRadius leftLabel hleft, hblueRightRadius hright, dist_comm]
        have hreach := le_triangleMaximum
          (blueSiblingRedTriangleReach configuration .right) leftLabel
        simp only [blueSiblingRedTriangleReach] at hreach
        nlinarith
    · cases leftLabel
      · simp [packing, blueSiblingRedTrianglePacking] at hleft
      · rw [hblueLeftRadius hleft, hredRadius rightLabel hright]
        have hreach := le_triangleMaximum
          (blueSiblingRedTriangleReach configuration .left) rightLabel
        simp only [blueSiblingRedTriangleReach] at hreach
        nlinarith
      · rw [hblueRightRadius hleft, hredRadius rightLabel hright]
        have hreach := le_triangleMaximum
          (blueSiblingRedTriangleReach configuration .right) rightLabel
        simp only [blueSiblingRedTriangleReach] at hreach
        nlinarith
    · exact (sameColorPair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hM
        (hblueDist leftLabel rightLabel hleft hright)).trans htwoM
  apply le_antisymm
  · unfold SixPointPacking.virtualDiameter
    apply Finset.sup'_le
    intro i hi
    apply Finset.sup'_le
    intro j hj
    exact hpair i j
  · let redLeft : packing.support := ⟨(.red, .left), by
      simp [packing, blueSiblingRedTrianglePacking]⟩
    let redRight : packing.support := ⟨(.red, .right), by
      simp [packing, blueSiblingRedTrianglePacking]⟩
    let blueLeft : packing.support := ⟨(.blue, .left), by
      simp [packing, blueSiblingRedTrianglePacking]⟩
    let blueRight : packing.support := ⟨(.blue, .right), by
      simp [packing, blueSiblingRedTrianglePacking]⟩
    have hdiameterL : 2 * L ≤ packing.virtualDiameter := by
      have hpairL := packing.pair_le_virtualDiameter redLeft redRight
      rw [hredRadius .left redLeft.property, hredRadius .right redRight.property,
        hLdist] at hpairL
      nlinarith [canonicalTriangleRadius_left_add_right (configuration .red .root)
        (configuration .red .left) (configuration .red .right)]
    have hdiameterM : 2 * M ≤ packing.virtualDiameter := by
      have hpairM := packing.pair_le_virtualDiameter blueLeft blueRight
      rw [hblueLeftRadius blueLeft.property, hblueRightRadius blueRight.property,
        hMdist] at hpairM
      linarith
    have hleftPoint (label : SixPointLabel) :
        blueSiblingRedTriangleReach configuration .left label + y ≤
          packing.virtualDiameter := by
      let red : packing.support := ⟨(.red, label), by
        cases label <;> simp [packing, blueSiblingRedTrianglePacking]⟩
      have hpairLeft := packing.pair_le_virtualDiameter blueLeft red
      rw [hblueLeftRadius blueLeft.property, hredRadius label red.property] at hpairLeft
      simp only [blueSiblingRedTriangleReach]
      linarith
    have hrightPoint (label : SixPointLabel) :
        blueSiblingRedTriangleReach configuration .right label + (M - y) ≤
          packing.virtualDiameter := by
      let red : packing.support := ⟨(.red, label), by
        cases label <;> simp [packing, blueSiblingRedTrianglePacking]⟩
      have hpairRight := packing.pair_le_virtualDiameter blueRight red
      rw [hblueRightRadius blueRight.property, hredRadius label red.property] at hpairRight
      simp only [blueSiblingRedTriangleReach]
      linarith
    have hdiameterLeft :
        y + triangleMaximum (blueSiblingRedTriangleReach configuration .left) ≤
          packing.virtualDiameter := by
      simp only [triangleMaximum, add_max, max_le_iff]
      exact ⟨by nlinarith [hleftPoint .root], by nlinarith [hleftPoint .left],
        by nlinarith [hleftPoint .right]⟩
    have hdiameterRight :
        M - y + triangleMaximum (blueSiblingRedTriangleReach configuration .right) ≤
          packing.virtualDiameter := by
      rw [show M - y + triangleMaximum (blueSiblingRedTriangleReach configuration .right) =
        triangleMaximum (blueSiblingRedTriangleReach configuration .right) + (M - y) by ring]
      simp only [triangleMaximum, max_add, max_le_iff]
      exact ⟨hrightPoint .root, hrightPoint .left, hrightPoint .right⟩
    simp only [siblingTriangleSplitDiameter, max_le_iff]
    exact ⟨hdiameterM, hdiameterL, hdiameterLeft, hdiameterRight⟩
end Besicovitch
