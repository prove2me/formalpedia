-- Prove2me | solution 1 for Besicovitch.exists_rootEdge_split_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:08.132994+00:00
-- url     : https://prove2.me/submissions/b3b23deb-42e2-47ba-9b76-c31036f47269

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
public import Theorems.hex_e1.hex_e4.Thm_Besicovitch_exists_triangleMaximum_eq
public import Theorems.hex_d2.hex_e4.Thm_Besicovitch_le_triangleMaximum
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
    {rootReach childReach : SixPointLabel → ℝ} (hR : 0 ≤ R) :
    (∃ x : ℝ, 0 ≤ x ∧ x ≤ R ∧
      rootEdgeSplitDiameter R M x rootReach childReach ≤ T) ↔
      2 * M ≤ T ∧ ( ∀ label, rootReach label ≤ T) ∧
      (∀ label, childReach label ≤ T) ∧
      ∀ rootLabel childLabel,
        R + rootReach rootLabel + childReach childLabel ≤ 2 * T := by
  constructor
  · rintro ⟨x, hx_zero, hx_R, hdiameter⟩
    simp only [rootEdgeSplitDiameter, rootEdgeCrossMaximum, max_le_iff] at hdiameter
    rcases hdiameter with ⟨hsame, hroot, hchild⟩
    refine ⟨hsame, ?_, ?_, ?_⟩
    · intro label
      nlinarith [le_triangleMaximum rootReach label]
    · intro label
      nlinarith [le_triangleMaximum childReach label]
    · intro rootLabel childLabel
      nlinarith [le_triangleMaximum rootReach rootLabel,
        le_triangleMaximum childReach childLabel]
  · rintro ⟨hsame, hroot, hchild, hbalanced⟩
    obtain ⟨rootLabel, hrootLabel⟩ := exists_triangleMaximum_eq rootReach
    obtain ⟨childLabel, hchildLabel⟩ := exists_triangleMaximum_eq childReach
    have hrootMax : triangleMaximum rootReach ≤ T := by
      rw [hrootLabel]
      exact hroot rootLabel
    have hchildMax : triangleMaximum childReach ≤ T := by
      rw [hchildLabel]
      exact hchild childLabel
    have hbalancedMax :
        R + triangleMaximum rootReach + triangleMaximum childReach ≤ 2 * T := by
      rw [hrootLabel, hchildLabel]
      exact hbalanced rootLabel childLabel
    let x := max 0 (R + triangleMaximum childReach - T)
    have hx_zero : 0 ≤ x := le_max_left _ _
    have hx_R : x ≤ R := by
      simp only [x, max_le_iff]
      constructor <;> linarith
    have hrootCross : x + triangleMaximum rootReach ≤ T := by
      simp only [x, max_add, max_le_iff]
      constructor <;> linarith
    have hchildCross : R - x + triangleMaximum childReach ≤ T := by
      nlinarith [le_max_right 0 (R + triangleMaximum childReach - T)]
    refine ⟨x, hx_zero, hx_R, ?_⟩
    simp only [rootEdgeSplitDiameter, rootEdgeCrossMaximum, max_le_iff]
    exact ⟨hsame, hrootCross, hchildCross⟩
end Besicovitch
