-- Prove2me | solution 1 for GlobalTheory.exists_pushout_of_nilpotent_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:31:36.805948+00:00
-- url     : https://prove2.me/submissions/ac6fb48c-0cca-4952-b42b-0ce69602301d

import Mathlib
import Definitions.hex_7a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutDataStatement
import Definitions.hex_b7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackAppOfIsBasisOpensStatement
import Definitions.hex_f3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutThickeningsOfIsPullbackSectionsStatement
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutOfNilpotentThickenings
import Theorems.hex_ed.hex_54.Thm_GlobalTheory_T_exists_pushout_data_on_basis
import Theorems.hex_ed.hex_f2.Thm_GlobalTheory_T_isPullback_app_of_isBasis_opens
import Theorems.hex_d7.hex_58.Thm_GlobalTheory_T_isPushout_thickenings_of_isPullback_sections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (Y₀ Y₁ Y₂ : Scheme.{0}) (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂), IsClosedImmersion i₁ → IsClosedImmersion i₂ → Surjective i₁ → Surjective i₂ → (∀ U : Y₁.Opens, IsAffineOpen U → IsNilpotent (RingHom.ker (i₁.app U).hom)) → (∀ U : Y₂.Opens, IsAffineOpen U → IsNilpotent (RingHom.ker (i₂.app U).hom)) → ∃ (Y : Scheme.{0}) (j₁ : Y₁ ⟶ Y) (j₂ : Y₂ ⟶ Y) (hw : i₁ ≫ j₁ = i₂ ≫ j₂), IsPushout i₁ i₂ j₁ j₂ ∧ IsClosedImmersion j₁ ∧ IsClosedImmersion j₂ ∧ ∀ V : Y.Opens, IsPullback (j₁.app V) (j₂.app V) (i₁.appLE (j₁ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) le_rfl) (i₂.appLE (j₂ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) (by rw [hw]; exact le_rfl)) := by
  intro Y₀ Y₁ Y₂ i₁ i₂ h1 h2 s1 s2 n1 n2
  obtain ⟨Y, j₁, j₂, hw, c1, c2, t1, t2, 𝒱, hb, hp⟩ := GlobalTheory.T.exists_pushout_data_on_basis Y₀ Y₁ Y₂ i₁ i₂ h1 h2 s1 s2 n1 n2
  have hall := GlobalTheory.T.isPullback_app_of_isBasis_opens Y₀ Y₁ Y₂ Y i₁ i₂ j₁ j₂ hw 𝒱 hb hp
  exact ⟨Y, j₁, j₂, hw, GlobalTheory.T.isPushout_thickenings_of_isPullback_sections Y₀ Y₁ Y₂ i₁ i₂ h1 h2 s1 s2 Y j₁ j₂ hw c1 c2 t1 t2 hall,
    c1, c2, hall⟩
end GlobalTheory
