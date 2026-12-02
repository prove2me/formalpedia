-- Prove2me | solution 1 for Besicovitch.rootEdge_failure_reduces_to_three_types
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:08:30.625163+00:00
-- url     : https://prove2.me/submissions/2cc8a90f-81d3-464d-aab9-58b7f58e8abf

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
theorem _root_.solution {R M T : ℝ}
    {rootReach childReach : SixPointLabel → ℝ} (hR : 0 < R)
    (hrootRoot : rootReach .root ≤ T - R) (hchildRoot : childReach .root ≤ T - R)
    (hleftLower : T - R ≤ rootReach .left)
    (hleftLargest : rootReach .right < rootReach .left)
    (hclose : ∀ label, label ≠ .root → rootReach label - R ≤ childReach label)
    (hroute : T < 2 * M ∨ (∃ label, T < rootReach label) ∨
      (∃ label, T < childReach label) ∨
      ∃ rootLabel childLabel,
        2 * T < R + rootReach rootLabel + childReach childLabel) :
    T < 2 * M ∨ 2 * T < R + rootReach .left + childReach .left ∨
      2 * T < R + rootReach .left + childReach .right := by
  rcases hroute with hinternal | hroot | hchild | hbalanced
  · exact Or.inl hinternal
  · rcases hroot with ⟨label, hlabel⟩
    cases label
    · exfalso
      linarith
    · exact Or.inr <| Or.inl <| by nlinarith [hclose .left (by simp)]
    · exact Or.inr <| Or.inr <| by
        nlinarith [hclose .right (by simp)]
  · rcases hchild with ⟨label, hlabel⟩
    cases label
    · exfalso
      linarith
    · exact Or.inr <| Or.inl <| by nlinarith
    · exact Or.inr <| Or.inr <| by nlinarith
  · rcases hbalanced with ⟨rootLabel, childLabel, hlabels⟩
    cases rootLabel <;> cases childLabel
    · exfalso
      linarith
    · exact Or.inr <| Or.inl <| by nlinarith
    · exact Or.inr <| Or.inr <| by nlinarith
    · exact Or.inr <| Or.inl <| by nlinarith [hclose .left (by simp)]
    · exact Or.inr <| Or.inl hlabels
    · exact Or.inr <| Or.inr hlabels
    · exact Or.inr <| Or.inr <| by nlinarith [hclose .right (by simp)]
    · exact Or.inr <| Or.inl <| by nlinarith
    · exact Or.inr <| Or.inr <| by nlinarith
end Besicovitch
