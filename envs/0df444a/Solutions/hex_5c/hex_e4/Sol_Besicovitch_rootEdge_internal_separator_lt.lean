-- Prove2me | solution 1 for Besicovitch.rootEdge_internal_separator_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:33.794049+00:00
-- url     : https://prove2.me/submissions/5893658d-16ea-416e-986e-7f8610c41207

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_53.hex_9f.Thm_Besicovitch_rootEdge_internal_expanded_lt
public import Theorems.hex_1c.hex_bf.Thm_Besicovitch_barC_mem_isolation_box
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
public import Theorems.hex_ff.hex_98.Thm_Besicovitch_one_lt_barC_and_barC_lt_two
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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1)
    (hp₁ : ‖p₁‖ ≤ 1) (hp₂ : ‖p₂‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1)
    (hredSeparation : barC ≤ ‖p₁ - p₂‖)
    (hblueSeparation : barC ≤ ‖w₁ - w₂‖) :
    19 * matchingFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
          ‖e - p₁ - w₁‖ ‖e - p₂ - w₂‖ +
        6 * redEndpointFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
          ‖w₁‖ ‖w₂‖ ‖e - p₁ - w₁‖ +
        24 * redRootEdgeInternalSlack barC ‖w₁ - w₂‖ ‖p₂‖ ‖w₁‖ ‖w₂‖ <
      0 := by
  have hexpanded := rootEdge_internal_expanded_lt e p₁ p₂ w₁ w₂ he hp₁ hp₂ hw₁ hw₂
    hredSeparation hblueSeparation
  have hcoefRed : 25 - 44 * barC ≤ 0 := by
    nlinarith [one_lt_barC_and_barC_lt_two.1]
  have hcoefBlue : 70 - 53 * barC ≤ 0 := by
    rcases barC_mem_isolation_box with ⟨hlower, hupper⟩
    norm_num at hlower hupper ⊢
    linarith
  have hredTerm := mul_le_mul_of_nonpos_left hredSeparation hcoefRed
  have hblueTerm := mul_le_mul_of_nonpos_left hblueSeparation hcoefBlue
  simp only [matchingFailureSlack, redEndpointFailureSlack, redRootEdgeInternalSlack]
  nlinarith
end Besicovitch
