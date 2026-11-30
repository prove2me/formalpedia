-- Prove2me | solution 1 for GlobalTheory.T.jointCover_sectionDetect_restrict_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:01.458678+00:00
-- url     : https://prove2.me/submissions/affbb40b-1ec8-45c3-bef4-3c8b5daf183d

import Mathlib
import Definitions.hex_e3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointCoverSectionDetectRestrictOpen
import Mathlib
import Definitions.hex_37.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointCoverSectionDetectRestrictOpenStatement
import Theorems.hex_c3.hex_69.Thm_GlobalTheory_cover_and_joint_inj_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Z Z₁ Z₂ : Scheme.{0}) (e₁ : Z₁ ⟶ Z) (e₂ : Z₂ ⟶ Z), (∀ z : Z, (∃ z₁, e₁ z₁ = z) ∨ ∃ z₂, e₂ z₂ = z) → (∀ (W : Z.Opens) (a b : Γ(Z, W)), e₁.app W a = e₁.app W b → e₂.app W a = e₂.app W b → a = b) → ∀ V : Z.Opens, (∀ z : V.toScheme, (∃ z₁, e₁.resLE V (e₁ ⁻¹ᵁ V) le_rfl z₁ = z) ∨ ∃ z₂, e₂.resLE V (e₂ ⁻¹ᵁ V) le_rfl z₂ = z) ∧ ∀ (W : V.toScheme.Opens) (a b : Γ(V.toScheme, W)), (e₁.resLE V (e₁ ⁻¹ᵁ V) le_rfl).app W a = (e₁.resLE V (e₁ ⁻¹ᵁ V) le_rfl).app W b → (e₂.resLE V (e₂ ⁻¹ᵁ V) le_rfl).app W a = (e₂.resLE V (e₂ ⁻¹ᵁ V) le_rfl).app W b → a = b := by
  first | exact @GlobalTheory.cover_and_joint_inj_restrict | exact GlobalTheory.cover_and_joint_inj_restrict | (intros; apply GlobalTheory.cover_and_joint_inj_restrict <;> assumption)
end _root_.GlobalTheory.T
