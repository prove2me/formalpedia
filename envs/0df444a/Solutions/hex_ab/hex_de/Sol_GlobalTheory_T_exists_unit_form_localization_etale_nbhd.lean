-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_form_localization_etale_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:59.445218+00:00
-- url     : https://prove2.me/submissions/f02ca60f-da8e-47b7-abe0-02c17c9e7b4f

import Mathlib
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitFormLocalizationEtaleNbhdStatement
import Theorems.hex_69.hex_90.Thm_GlobalTheory_DivUnitForm_unit_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B A₂ : Type) [CommRing B] [CommRing A₂] [Algebra B A₂] (f : B), IsExcisionNbhd B A₂ f → ∀ c : (Localization.Away (algebraMap B A₂ f))ˣ, ∃ (b₁ : B) (m : ℕ) (e : A₂), e - 1 ∈ Ideal.span {algebraMap B A₂ f} ∧ algebraMap A₂ (Localization.Away (algebraMap B A₂ f)) (algebraMap B A₂ b₁) = (c : Localization.Away (algebraMap B A₂ f)) * algebraMap A₂ (Localization.Away (algebraMap B A₂ f)) (e * algebraMap B A₂ f ^ m) := by
  first | (exact @GlobalTheory.DivUnitForm.unit_form) | (exact GlobalTheory.DivUnitForm.unit_form) | (intros; apply GlobalTheory.DivUnitForm.unit_form  <;> assumption)
end _root_.GlobalTheory.T
