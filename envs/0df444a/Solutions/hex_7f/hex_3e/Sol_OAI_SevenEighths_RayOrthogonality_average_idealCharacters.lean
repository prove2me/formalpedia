-- Prove2me | solution 1 for OAI.SevenEighths.RayOrthogonality.average_idealCharacters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T05:07:31.532206+00:00
-- url     : https://prove2.me/submissions/7c8e68bb-d714-4cb1-9c3c-f092597057d3

import Definitions.hex_9b.hex_09.Def_OAI_NumberTheory_DirichletL_IdealCharacter
import Mathlib.NumberTheory.MulChar.Duality
import Definitions.hex_96.hex_eb.Def_OAI_NumberTheory_DirichletL_RayOrthogonality
import Theorems.hex_5f.hex_7d.Thm_OAI_SevenEighths_RayOrthogonality_rayCard_pos
import Theorems.hex_dd.hex_6c.Thm_OAI_SevenEighths_RayOrthogonality_sum_idealCharacters
import Theorems.hex_cb.hex_68.Thm_OAI_SevenEighths_CharacterTransport_pullback_apply
import Theorems.hex_5d.hex_84.Thm_OAI_SevenEighths_CharacterTransport_pullback_mul
import Theorems.hex_4b.hex_e4.Thm_OAI_SevenEighths_CharacterTransport_pullback_symm
import Theorems.hex_87.hex_07.Thm_OAI_SevenEighths_ConductorPresentation_quotientCharacter_mk
import Theorems.hex_5b.hex_f6.Thm_OAI_SevenEighths_IdealCharacter_ofResidue_bot
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_apply
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_mul
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_symm
attribute [local simp] OAI.SevenEighths.ConductorPresentation.quotientCharacter_mk
attribute [local simp] OAI.SevenEighths.IdealCharacter.ofResidue_bot



set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.RayOrthogonality
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A] (M : Ideal A) [Finite (A ⧸ M)]
variable [IsDomain A] [IsPrincipalIdealRing A]
namespace OAI.SevenEighths.RayOrthogonality
theorem _root_.solution (I : Ideal A) :
    (∑ χ : rayCharacters M, idealCharacter M χ I) / (rayCard M : ℂ) =
      if I ∈ principalIdeals M then 1 else 0 := by
  rw [sum_idealCharacters]
  have hn : (rayCard M : ℂ) ≠ 0 := by exact_mod_cast (rayCard_pos M).ne'
  split_ifs <;> simp [hn]
end OAI.SevenEighths.RayOrthogonality
