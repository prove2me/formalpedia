-- Prove2me | solution 1 for Besicovitch.red_root_blue_triangle_score_nonnegative_of_row_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:59:34.653159+00:00
-- url     : https://prove2.me/submissions/7bc5ac7b-9f76-4a41-9844-663f389e6848

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_f8.hex_4f.Def_Besicovitch_SixPoint_RowColumnRescue
public import Theorems.hex_fb.hex_4b.Thm_Besicovitch_row_obstruction_excludes_root_triangle_endpoint
public import Theorems.hex_be.hex_99.Thm_Besicovitch_redRootBlueTrianglePacking_totalRadius
public import Theorems.hex_cf.hex_43.Thm_Besicovitch_SixPointConfiguration_dist_bluePullback
public import Theorems.hex_8d.hex_40.Thm_Besicovitch_SixPointConfiguration_dist_red_blue_eq_norm
public import Theorems.hex_eb.hex_45.Thm_Besicovitch_SixPointConfiguration_norm_bluePullback_le_one
public import Theorems.hex_b1.hex_57.Thm_Besicovitch_SixPointConfiguration_norm_redDisplacement_le_one
public import Theorems.hex_05.hex_be.Thm_Besicovitch_SixPointConfiguration_norm_rootDisplacement
public import Theorems.hex_2b.hex_21.Thm_Besicovitch_SixPointConfiguration_two_mul_le_dist_bluePullback
public import Theorems.hex_1c.hex_bf.Thm_Besicovitch_barC_mem_isolation_box
public import Theorems.hex_99.hex_9e.Thm_Besicovitch_barC_pos
public import Theorems.hex_52.hex_f6.Thm_Besicovitch_canonicalTriangleRadius_le_one
public import Theorems.hex_e0.hex_59.Thm_Besicovitch_canonicalTriangleRadius_left_add_right
public import Theorems.hex_8c.hex_b3.Thm_Besicovitch_canonicalTriangleRadius_root_add_left
public import Theorems.hex_5d.hex_58.Thm_Besicovitch_canonicalTriangleRadius_root_add_right
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
public import Theorems.hex_ff.hex_98.Thm_Besicovitch_one_lt_barC_and_barC_lt_two
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates


section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
omit [NormedAddCommGroup E] in
@[simp] private theorem trianglePoint_configuration (configuration : SixPointConfiguration E)
    (color : SixPointColor) (label : SixPointLabel) :
    trianglePoint (configuration color .root) (configuration color .left)
      (configuration color .right) label = configuration color label := by
  cases label <;> rfl
private theorem redRootBlueTrianglePacking_radius_blue
    (configuration : SixPointConfiguration E)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    (label : SixPointLabel)
    (hlabel : (.blue, label) ∈
      (redRootBlueTrianglePacking configuration hblueLeft hblueRight).support) :
    (redRootBlueTrianglePacking configuration hblueLeft hblueRight).radius
        ⟨(.blue, label), hlabel⟩ =
      canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
        (configuration .blue .right) label := by
  cases label <;> rfl
private theorem canonicalTriangle_pair_le {X : Type*} [PseudoMetricSpace X]
    (root left right : X) (hleft : dist root left ≤ 1) (hright : dist root right ≤ 1)
    {target : ℝ} (htarget : 2 ≤ target)
    (hdist : ∀ leftLabel rightLabel,
      2 * dist (trianglePoint root left right leftLabel)
        (trianglePoint root left right rightLabel) ≤ target)
    (leftLabel rightLabel : SixPointLabel) :
    dist (trianglePoint root left right leftLabel) (trianglePoint root left right rightLabel) +
        canonicalTriangleRadius root left right leftLabel +
      canonicalTriangleRadius root left right rightLabel ≤ target := by
  cases leftLabel <;> cases rightLabel
  · simp only [trianglePoint, dist_self, zero_add]
    nlinarith [canonicalTriangleRadius_le_one root left right hleft hright .root]
  · simp only [trianglePoint]
    nlinarith [canonicalTriangleRadius_root_add_left root left right, hdist .root .left]
  · simp only [trianglePoint]
    nlinarith [canonicalTriangleRadius_root_add_right root left right, hdist .root .right]
  · simp only [trianglePoint]
    nlinarith [canonicalTriangleRadius_root_add_left root left right, hdist .left .root,
      dist_comm left root]
  · simp only [trianglePoint, dist_self, zero_add]
    nlinarith [canonicalTriangleRadius_le_one root left right hleft hright .left]
  · simp only [trianglePoint]
    have h := hdist .left .right
    simp only [trianglePoint] at h
    nlinarith [canonicalTriangleRadius_left_add_right root left right]
  · simp only [trianglePoint]
    nlinarith [canonicalTriangleRadius_root_add_right root left right, hdist .right .root,
      dist_comm right root]
  · simp only [trianglePoint]
    have h := hdist .right .left
    simp only [trianglePoint] at h
    nlinarith [canonicalTriangleRadius_left_add_right root left right, dist_comm right left]
  · simp only [trianglePoint, dist_self, zero_add]
    nlinarith [canonicalTriangleRadius_le_one root left right hleft hright .right]
private theorem triangle_pair_dist_le (configuration : SixPointConfiguration E)
    (color : SixPointColor)
    (hleft : dist (configuration color .root) (configuration color .left) ≤ 1)
    (hright : dist (configuration color .root) (configuration color .right) ≤ 1)
    {target : ℝ} (htargetTwo : 2 ≤ target)
    (htargetSibling :
      2 * dist (configuration color .left) (configuration color .right) ≤ target) :
    ∀ leftLabel rightLabel,
      2 * dist (configuration color leftLabel) (configuration color rightLabel) ≤ target := by
  intro leftLabel rightLabel
  cases leftLabel <;> cases rightLabel
  · simpa using le_trans (by norm_num : (0 : ℝ) ≤ 2) htargetTwo
  · nlinarith [hleft]
  · nlinarith [hright]
  · rw [dist_comm]
    nlinarith [hleft]
  · simpa using le_trans (by norm_num : (0 : ℝ) ≤ 2) htargetTwo
  · exact htargetSibling
  · rw [dist_comm]
    nlinarith [hright]
  · simpa only [dist_comm] using htargetSibling
  · simpa using le_trans (by norm_num : (0 : ℝ) ≤ 2) htargetTwo
private theorem red_root_blue_triangle_cross_le (configuration : SixPointConfiguration E)
    (h : configuration.IsAdmissibleAt barS) {target : ℝ}
    (hroot : 2 +
      (dist (configuration .blue .root) (configuration .blue .left) +
        dist (configuration .blue .root) (configuration .blue .right) -
          dist (configuration .blue .left) (configuration .blue .right)) / 2 ≤ target)
    (hleft :
      ‖configuration.rootDisplacement - configuration.bluePullback .left‖ + 1 +
        (dist (configuration .blue .root) (configuration .blue .left) +
          dist (configuration .blue .left) (configuration .blue .right) -
            dist (configuration .blue .root) (configuration .blue .right)) / 2 ≤ target)
    (hright :
      ‖configuration.rootDisplacement - configuration.bluePullback .right‖ + 1 +
        (dist (configuration .blue .root) (configuration .blue .right) +
          dist (configuration .blue .left) (configuration .blue .right) -
            dist (configuration .blue .root) (configuration .blue .left)) / 2 ≤ target) :
    ∀ label,
      dist (configuration .red .root) (configuration .blue label) + 1 +
        canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
          (configuration .blue .right) label ≤ target := by
  intro label
  cases label
  · simp only [canonicalTriangleRadius]
    rw [h.root_distance]
    simpa only [one_add_one_eq_two] using hroot
  · simp only [canonicalTriangleRadius, configuration.dist_red_blue_eq_norm]
    simpa only [SixPointConfiguration.redDisplacement, sub_self, sub_zero] using hleft
  · simp only [canonicalTriangleRadius, configuration.dist_red_blue_eq_norm]
    simpa only [SixPointConfiguration.redDisplacement, sub_self, sub_zero] using hright
private theorem redRootBlueTrianglePacking_virtualDiameter_le
    (configuration : SixPointConfiguration E)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1)
    {target : ℝ} (hroot : 2 ≤ target)
    (hblue : ∀ leftLabel rightLabel,
      2 * dist (configuration .blue leftLabel) (configuration .blue rightLabel) ≤ target)
    (hcross : ∀ label,
      dist (configuration .red .root) (configuration .blue label) + 1 +
        canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
          (configuration .blue .right) label ≤ target) :
    (redRootBlueTrianglePacking configuration hblueLeft hblueRight).virtualDiameter ≤
      target := by
  let packing := redRootBlueTrianglePacking configuration hblueLeft hblueRight
  have hpair (i j : packing.support) :
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
        packing.radius i + packing.radius j ≤ target := by
    rcases i with ⟨⟨leftColor, leftLabel⟩, hleft⟩
    rcases j with ⟨⟨rightColor, rightLabel⟩, hright⟩
    cases leftColor <;> cases rightColor
    · cases leftLabel <;> cases rightLabel
      · dsimp [packing, redRootBlueTrianglePacking]
        simpa only [dist_self, zero_add, one_add_one_eq_two] using hroot
      all_goals simp [packing, redRootBlueTrianglePacking] at hleft hright
    · cases leftLabel
      · cases rightLabel
        · simpa [packing, redRootBlueTrianglePacking] using hcross .root
        · simpa [packing, redRootBlueTrianglePacking] using hcross .left
        · simpa [packing, redRootBlueTrianglePacking] using hcross .right
      · simp [packing, redRootBlueTrianglePacking] at hleft
      · simp [packing, redRootBlueTrianglePacking] at hleft
    · cases rightLabel
      · cases leftLabel
        · have h := hcross .root
          simp only [packing, redRootBlueTrianglePacking] at h ⊢
          rw [dist_comm] at h
          linarith
        · have h := hcross .left
          simp only [packing, redRootBlueTrianglePacking] at h ⊢
          rw [dist_comm] at h
          linarith
        · have h := hcross .right
          simp only [packing, redRootBlueTrianglePacking] at h ⊢
          rw [dist_comm] at h
          linarith
      · simp [packing, redRootBlueTrianglePacking] at hright
      · simp [packing, redRootBlueTrianglePacking] at hright
    · let hdist : ∀ leftLabel rightLabel,
          2 * dist (trianglePoint (configuration .blue .root) (configuration .blue .left)
            (configuration .blue .right) leftLabel)
            (trianglePoint (configuration .blue .root) (configuration .blue .left)
              (configuration .blue .right) rightLabel) ≤ target := by
        intro leftLabel rightLabel
        simpa only [trianglePoint_configuration] using hblue leftLabel rightLabel
      dsimp only [packing]
      rw [redRootBlueTrianglePacking_radius_blue configuration hblueLeft hblueRight
          leftLabel hleft,
        redRootBlueTrianglePacking_radius_blue configuration hblueLeft hblueRight
          rightLabel hright]
      simpa only [trianglePoint_configuration] using
        canonicalTriangle_pair_le (configuration .blue .root) (configuration .blue .left)
          (configuration .blue .right) hblueLeft hblueRight hroot hdist leftLabel rightLabel
  unfold SixPointPacking.virtualDiameter
  apply Finset.sup'_le
  intro i hi
  apply Finset.sup'_le
  intro j hj
  exact hpair i j
private theorem barC_row_rescue_gaps :
    0 < 3 * barC - 4 ∧ 0 < barC ^ 2 + (3 / 2) * barC - 3 ∧
      2 < barC * (1 + barC) := by
  rcases barC_mem_isolation_box with ⟨hlower, hupper⟩
  norm_num at hlower hupper ⊢
  constructor
  · linarith
  · constructor <;> nlinarith [sq_nonneg (barC - 1)]
private theorem root_triangle_target_bounds {E : Type*} [NormedAddCommGroup E]
    (e w₁ w₂ : E) (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1)
    (hM : barC ≤ ‖w₁ - w₂‖)
    (hleft : ‖e - w₁‖ < barC - 1 +
      ((barC - 1) * (‖w₁‖ + barC) + (barC + 1) * ‖w₂‖) / 2)
    (hright : ‖e - w₂‖ < barC - 1 +
      ((barC - 1) * (‖w₂‖ + barC) + (barC + 1) * ‖w₁‖) / 2) :
    let M := ‖w₁ - w₂‖
    let target := barC * (1 + (‖w₁‖ + ‖w₂‖ + M) / 2)
    2 ≤ target ∧ 2 * M ≤ target ∧
      2 + (‖w₁‖ + ‖w₂‖ - M) / 2 ≤ target ∧
      ‖e - w₁‖ + 1 + (‖w₁‖ + M - ‖w₂‖) / 2 ≤ target ∧
      ‖e - w₂‖ + 1 + (‖w₂‖ + M - ‖w₁‖) / 2 ≤ target := by
  dsimp only
  have hsum : ‖w₁ - w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_sub_le w₁ w₂
  have hsumTwo : ‖w₁‖ + ‖w₂‖ ≤ 2 := by linarith
  have hMtwo : ‖w₁ - w₂‖ ≤ 2 := hsum.trans hsumTwo
  have htargetLower :
      barC * (1 + ‖w₁ - w₂‖) ≤
        barC * (1 + (‖w₁‖ + ‖w₂‖ + ‖w₁ - w₂‖) / 2) := by
    apply mul_le_mul_of_nonneg_left _ barC_pos.le
    linarith
  have hcc := mul_le_mul_of_nonneg_left hM barC_pos.le
  have htargetTwo : 2 ≤
      barC * (1 + (‖w₁‖ + ‖w₂‖ + ‖w₁ - w₂‖) / 2) :=
    (barC_row_rescue_gaps.2.2.le.trans (by nlinarith)).trans htargetLower
  have hnegative : barC - 2 ≤ 0 := by linarith [one_lt_barC_and_barC_lt_two.2]
  have hMpart := mul_le_mul_of_nonpos_left hMtwo hnegative
  have htargetM : 2 * ‖w₁ - w₂‖ ≤
      barC * (1 + (‖w₁‖ + ‖w₂‖ + ‖w₁ - w₂‖) / 2) :=
    (show 2 * ‖w₁ - w₂‖ ≤ barC * (1 + ‖w₁ - w₂‖) by
      nlinarith [barC_row_rescue_gaps.1]).trans htargetLower
  have hMmul : barC * (barC + 1) ≤ barC * (‖w₁ - w₂‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) barC_pos.le
  have hMcoef := mul_le_mul_of_nonneg_left hM
    (sub_nonneg.mpr one_lt_barC_and_barC_lt_two.1.le)
  exact ⟨htargetTwo, htargetM, by nlinarith [barC_row_rescue_gaps.2.1],
    by nlinarith, by nlinarith⟩
private theorem row_obstruction_endpoint_bounds [InnerProductSpace ℝ E]
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (redLabel : SixPointLabel) (hredLabel : redLabel ≠ .root)
    (hrow :
      2 + 2 * (barC - 1) *
          dist (configuration .red .left) (configuration .red .right) +
          (2 * barC - 1) *
            dist (configuration .blue .left) (configuration .blue .right) ≤
        dist (configuration .red redLabel) (configuration .blue .left) +
          dist (configuration .red redLabel) (configuration .blue .right)) :
    let e := configuration.rootDisplacement
    let w₁ := configuration.bluePullback .left
    let w₂ := configuration.bluePullback .right
    ‖e - w₁‖ < barC - 1 +
        ((barC - 1) * (‖w₁‖ + barC) + (barC + 1) * ‖w₂‖) / 2 ∧
      ‖e - w₂‖ < barC - 1 +
        ((barC - 1) * (‖w₂‖ + barC) + (barC + 1) * ‖w₁‖) / 2 := by
  dsimp only
  let p := configuration.redDisplacement redLabel
  have he := configuration.norm_rootDisplacement h
  have hp := configuration.norm_redDisplacement_le_one h hredLabel
  have hw₁ := configuration.norm_bluePullback_le_one h (by simp : SixPointLabel.left ≠ .root)
  have hw₂ := configuration.norm_bluePullback_le_one h (by simp : SixPointLabel.right ≠ .root)
  have hM : barC ≤
      ‖configuration.bluePullback .left - configuration.bluePullback .right‖ := by
    have hM' := configuration.two_mul_le_dist_bluePullback h
    rw [barS, show 2 * (barC / 2) = barC by ring, dist_eq_norm] at hM'
    exact hM'
  have hL := h.sibling_distance .red
  rw [barS, show 2 * (barC / 2) = barC by ring] at hL
  have hMdist : dist (configuration .blue .left) (configuration .blue .right) =
      ‖configuration.bluePullback .left - configuration.bluePullback .right‖ := by
    rw [← configuration.dist_bluePullback .left .right, dist_eq_norm]
  have hfactor1 : 0 ≤ 2 * (barC - 1) := by nlinarith [one_lt_barC_and_barC_lt_two.1]
  have hfactor2 : 0 ≤ 2 * barC - 1 := by nlinarith [one_lt_barC_and_barC_lt_two.1]
  have hredPart := mul_le_mul_of_nonneg_left hL hfactor1
  have hbluePart := mul_le_mul_of_nonneg_left hM hfactor2
  rw [hMdist, configuration.dist_red_blue_eq_norm redLabel .left,
    configuration.dist_red_blue_eq_norm redLabel .right] at hrow
  have hrowVector : 4 * barC ^ 2 - 3 * barC + 2 ≤
      ‖configuration.rootDisplacement - p - configuration.bluePullback .left‖ +
        ‖configuration.rootDisplacement - p - configuration.bluePullback .right‖ := by nlinarith
  exact ⟨row_obstruction_excludes_root_triangle_endpoint _ p _ _ he hp hw₁ hw₂ hM hrowVector,
    row_obstruction_excludes_root_triangle_endpoint _ p _ _ he hp hw₂ hw₁
      (by simpa [norm_sub_rev] using hM) (by simpa [add_comm] using hrowVector)⟩
private theorem red_root_blue_triangle_target_bounds
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (hleft :
      ‖configuration.rootDisplacement - configuration.bluePullback .left‖ < barC - 1 +
        ((barC - 1) * (‖configuration.bluePullback .left‖ + barC) +
          (barC + 1) * ‖configuration.bluePullback .right‖) / 2)
    (hright :
      ‖configuration.rootDisplacement - configuration.bluePullback .right‖ < barC - 1 +
        ((barC - 1) * (‖configuration.bluePullback .right‖ + barC) +
          (barC + 1) * ‖configuration.bluePullback .left‖) / 2) :
    let target := barC * (1 +
      (dist (configuration .blue .root) (configuration .blue .left) +
        dist (configuration .blue .root) (configuration .blue .right) +
          dist (configuration .blue .left) (configuration .blue .right)) / 2)
    2 ≤ target ∧
      2 * dist (configuration .blue .left) (configuration .blue .right) ≤ target ∧
      2 + (dist (configuration .blue .root) (configuration .blue .left) +
        dist (configuration .blue .root) (configuration .blue .right) -
          dist (configuration .blue .left) (configuration .blue .right)) / 2 ≤ target ∧
      ‖configuration.rootDisplacement - configuration.bluePullback .left‖ + 1 +
        (dist (configuration .blue .root) (configuration .blue .left) +
          dist (configuration .blue .left) (configuration .blue .right) -
            dist (configuration .blue .root) (configuration .blue .right)) / 2 ≤ target ∧
      ‖configuration.rootDisplacement - configuration.bluePullback .right‖ + 1 +
        (dist (configuration .blue .root) (configuration .blue .right) +
          dist (configuration .blue .left) (configuration .blue .right) -
            dist (configuration .blue .root) (configuration .blue .left)) / 2 ≤ target := by
  dsimp only
  have hw₁ := configuration.norm_bluePullback_le_one h
    (by simp : SixPointLabel.left ≠ .root)
  have hw₂ := configuration.norm_bluePullback_le_one h
    (by simp : SixPointLabel.right ≠ .root)
  have hMdist : dist (configuration .blue .left) (configuration .blue .right) =
      ‖configuration.bluePullback .left - configuration.bluePullback .right‖ := by
    rw [← configuration.dist_bluePullback .left .right, dist_eq_norm]
  have hb₁dist : dist (configuration .blue .root) (configuration .blue .left) =
      ‖configuration.bluePullback .left‖ := by
    simp [SixPointConfiguration.bluePullback, dist_eq_norm]
  have hb₂dist : dist (configuration .blue .root) (configuration .blue .right) =
      ‖configuration.bluePullback .right‖ := by
    simp [SixPointConfiguration.bluePullback, dist_eq_norm]
  have hM : barC ≤
      ‖configuration.bluePullback .left - configuration.bluePullback .right‖ := by
    have hM' := configuration.two_mul_le_dist_bluePullback h
    rw [barS, show 2 * (barC / 2) = barC by ring, dist_eq_norm] at hM'
    exact hM'
  rw [hb₁dist, hb₂dist, hMdist]
  exact root_triangle_target_bounds configuration.rootDisplacement
    (configuration.bluePullback .left) (configuration.bluePullback .right)
    hw₁ hw₂ hM hleft hright
private theorem redRootBlueTrianglePacking_virtualDiameter_le_of_endpoint_bounds
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (hleft :
      ‖configuration.rootDisplacement - configuration.bluePullback .left‖ < barC - 1 +
        ((barC - 1) * (‖configuration.bluePullback .left‖ + barC) +
          (barC + 1) * ‖configuration.bluePullback .right‖) / 2)
    (hright :
      ‖configuration.rootDisplacement - configuration.bluePullback .right‖ < barC - 1 +
        ((barC - 1) * (‖configuration.bluePullback .right‖ + barC) +
          (barC + 1) * ‖configuration.bluePullback .left‖) / 2) :
    (redRootBlueTrianglePacking configuration
      (h.child_distance .blue .left (by simp))
      (h.child_distance .blue .right (by simp))).virtualDiameter ≤
        barC * (1 +
          (dist (configuration .blue .root) (configuration .blue .left) +
            dist (configuration .blue .root) (configuration .blue .right) +
              dist (configuration .blue .left) (configuration .blue .right)) / 2) := by
  let target := barC * (1 +
    (dist (configuration .blue .root) (configuration .blue .left) +
      dist (configuration .blue .root) (configuration .blue .right) +
        dist (configuration .blue .left) (configuration .blue .right)) / 2)
  obtain ⟨htargetTwo, htargetSibling, hrootTarget, hleftTarget, hrightTarget⟩ :=
    red_root_blue_triangle_target_bounds configuration h hleft hright
  change 2 ≤ target at htargetTwo
  change
    2 * dist (configuration .blue .left) (configuration .blue .right) ≤ target at htargetSibling
  change _ ≤ target at hrootTarget hleftTarget hrightTarget
  have hblueLeft := h.child_distance .blue .left (by simp)
  have hblueRight := h.child_distance .blue .right (by simp)
  have hblue := triangle_pair_dist_le configuration .blue hblueLeft hblueRight
    htargetTwo htargetSibling
  have hcross := red_root_blue_triangle_cross_le configuration h hrootTarget
    hleftTarget hrightTarget
  exact redRootBlueTrianglePacking_virtualDiameter_le configuration hblueLeft hblueRight
    htargetTwo hblue hcross
private theorem redRootBlueTriangle_score_nonnegative_of_endpoint_bounds
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (hleft :
      ‖configuration.rootDisplacement - configuration.bluePullback .left‖ < barC - 1 +
        ((barC - 1) * (‖configuration.bluePullback .left‖ + barC) +
          (barC + 1) * ‖configuration.bluePullback .right‖) / 2)
    (hright :
      ‖configuration.rootDisplacement - configuration.bluePullback .right‖ < barC - 1 +
        ((barC - 1) * (‖configuration.bluePullback .right‖ + barC) +
          (barC + 1) * ‖configuration.bluePullback .left‖) / 2) :
    0 ≤ (redRootBlueTrianglePacking configuration
      (h.child_distance .blue .left (by simp))
      (h.child_distance .blue .right (by simp))).score barS := by
  have hvirtual := redRootBlueTrianglePacking_virtualDiameter_le_of_endpoint_bounds
    configuration h hleft hright
  rw [SixPointPacking.score, redRootBlueTrianglePacking_totalRadius]
  simp only [barS]
  rw [show 2 * (barC / 2) = barC by ring]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ barC_pos).2
  simpa only [mul_comm] using hvirtual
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
theorem _root_.solution [InnerProductSpace ℝ E]
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (redLabel : SixPointLabel) (hredLabel : redLabel ≠ .root)
    (hrow :
      2 + 2 * (barC - 1) *
          dist (configuration .red .left) (configuration .red .right) +
          (2 * barC - 1) *
            dist (configuration .blue .left) (configuration .blue .right) ≤
        dist (configuration .red redLabel) (configuration .blue .left) +
          dist (configuration .red redLabel) (configuration .blue .right)) :
    0 ≤ (redRootBlueTrianglePacking configuration
      (h.child_distance .blue .left (by simp))
      (h.child_distance .blue .right (by simp))).score barS := by
  obtain ⟨hleft, hright⟩ :=
    row_obstruction_endpoint_bounds configuration h redLabel hredLabel hrow
  exact redRootBlueTriangle_score_nonnegative_of_endpoint_bounds configuration h hleft hright
end Besicovitch
