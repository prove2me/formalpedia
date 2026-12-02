-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.redRootEdgeInternalSlack_neg_of_matching_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:48.934069+00:00
-- url     : https://prove2.me/submissions/8bc9681b-4ac9-4669-83ae-ba3463a37364

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_27.hex_97.Thm_Besicovitch_redRootEdgeInternalSlack_neg
public import Theorems.hex_cf.hex_43.Thm_Besicovitch_SixPointConfiguration_dist_bluePullback
public import Theorems.hex_31.hex_17.Thm_Besicovitch_SixPointConfiguration_dist_redDisplacement
public import Theorems.hex_8d.hex_40.Thm_Besicovitch_SixPointConfiguration_dist_red_blue_eq_norm
public import Theorems.hex_eb.hex_45.Thm_Besicovitch_SixPointConfiguration_norm_bluePullback_le_one
public import Theorems.hex_b1.hex_57.Thm_Besicovitch_SixPointConfiguration_norm_redDisplacement_le_one
public import Theorems.hex_05.hex_be.Thm_Besicovitch_SixPointConfiguration_norm_rootDisplacement
public import Theorems.hex_2b.hex_21.Thm_Besicovitch_SixPointConfiguration_two_mul_le_dist_bluePullback
public import Theorems.hex_ef.hex_14.Thm_Besicovitch_SixPointConfiguration_two_mul_le_dist_redDisplacement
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
namespace SixPointConfiguration
theorem _root_.solution
    [InnerProductSpace ℝ E]
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (hmatching : 0 ≤ matchingFailureSlack barC
      (dist (configuration .red .left) (configuration .red .right))
      (dist (configuration .blue .left) (configuration .blue .right))
      (dist (configuration .red .left) (configuration .blue .left))
      (dist (configuration .red .right) (configuration .blue .right)))
    (hendpoint : 0 ≤ redEndpointFailureSlack barC
      (dist (configuration .red .left) (configuration .red .right))
      (dist (configuration .blue .left) (configuration .blue .right))
      (dist (configuration .blue .root) (configuration .blue .left))
      (dist (configuration .blue .root) (configuration .blue .right))
      (dist (configuration .red .left) (configuration .blue .left))) :
    redRootEdgeInternalSlack barC
      (dist (configuration .blue .left) (configuration .blue .right))
      (dist (configuration .red .root) (configuration .red .right))
      (dist (configuration .blue .root) (configuration .blue .left))
      (dist (configuration .blue .root) (configuration .blue .right)) < 0 := by
  let e := configuration.rootDisplacement
  let p₁ := configuration.redDisplacement .left
  let p₂ := configuration.redDisplacement .right
  let w₁ := configuration.bluePullback .left
  let w₂ := configuration.bluePullback .right
  have hL : ‖p₁ - p₂‖ =
      dist (configuration .red .left) (configuration .red .right) := by
    rw [← dist_eq_norm, configuration.dist_redDisplacement]
  have hM : ‖w₁ - w₂‖ =
      dist (configuration .blue .left) (configuration .blue .right) := by
    rw [← dist_eq_norm, configuration.dist_bluePullback]
  have hr₂ : ‖p₂‖ = dist (configuration .red .root) (configuration .red .right) := by
    simp [p₂, SixPointConfiguration.redDisplacement, dist_eq_norm, norm_sub_rev]
  have hb₁ : ‖w₁‖ = dist (configuration .blue .root) (configuration .blue .left) := by
    simp [w₁, SixPointConfiguration.bluePullback, dist_eq_norm]
  have hb₂ : ‖w₂‖ = dist (configuration .blue .root) (configuration .blue .right) := by
    simp [w₂, SixPointConfiguration.bluePullback, dist_eq_norm]
  have hB₁₁ : ‖e - p₁ - w₁‖ =
      dist (configuration .red .left) (configuration .blue .left) := by
    exact (configuration.dist_red_blue_eq_norm .left .left).symm
  have hB₂₂ : ‖e - p₂ - w₂‖ =
      dist (configuration .red .right) (configuration .blue .right) := by
    exact (configuration.dist_red_blue_eq_norm .right .right).symm
  have hredSeparation : barC ≤ ‖p₁ - p₂‖ := by
    have hsibling := configuration.two_mul_le_dist_redDisplacement h
    rw [barS, show 2 * (barC / 2) = barC by ring, dist_eq_norm] at hsibling
    exact hsibling
  have hblueSeparation : barC ≤ ‖w₁ - w₂‖ := by
    have hsibling := configuration.two_mul_le_dist_bluePullback h
    rw [barS, show 2 * (barC / 2) = barC by ring, dist_eq_norm] at hsibling
    exact hsibling
  have hnegative := redRootEdgeInternalSlack_neg e p₁ p₂ w₁ w₂
    (configuration.norm_rootDisplacement h)
    (configuration.norm_redDisplacement_le_one h (by simp))
    (configuration.norm_redDisplacement_le_one h (by simp))
    (configuration.norm_bluePullback_le_one h (by simp))
    (configuration.norm_bluePullback_le_one h (by simp)) hredSeparation hblueSeparation
    (by simpa only [hL, hM, hB₁₁, hB₂₂] using hmatching)
    (by simpa only [hL, hM, hb₁, hb₂, hB₁₁] using hendpoint)
  simpa only [hM, hr₂, hb₁, hb₂] using hnegative
end SixPointConfiguration
end Besicovitch
