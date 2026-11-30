-- Prove2me | solution 1 for OAI.SevenEighths.ConductorPresentation.exists_primitive_presentation_above_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:49:25.371653+00:00
-- url     : https://prove2.me/submissions/e6350f6b-b69a-43af-aee0-a9f62ead3255

import Definitions.hex_e9.hex_87.Def_OAI_NumberTheory_DirichletL_ConductorBounds
import Definitions.hex_68.hex_cd.Def_OAI_NumberTheory_DirichletL_CharacterTransport
import Definitions.hex_27.hex_69.Def_OAI_NumberTheory_DirichletL_ConductorPresentation
import Theorems.hex_87.hex_07.Thm_OAI_SevenEighths_ConductorPresentation_quotientCharacter_mk
import Theorems.hex_c6.hex_51.Thm_OAI_SevenEighths_ConductorPresentation_primitive_quotientCharacter
import Theorems.hex_bd.hex_8e.Thm_OAI_SevenEighths_ConductorPresentation_source_le_comap
import Theorems.hex_6d.hex_2a.Thm_OAI_SevenEighths_ConductorPresentation_comap_ne_bot
import Theorems.hex_cb.hex_68.Thm_OAI_SevenEighths_CharacterTransport_pullback_apply
import Theorems.hex_5d.hex_84.Thm_OAI_SevenEighths_CharacterTransport_pullback_mul
import Theorems.hex_4b.hex_e4.Thm_OAI_SevenEighths_CharacterTransport_pullback_symm
import Theorems.hex_30.hex_51.Thm_OAI_SevenEighths_FiniteConductor_exists_primitive_residue_quotient_above_with_norm_and_mask
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_apply
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_mul
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_symm


attribute [local simp] OAI.SevenEighths.ConductorPresentation.quotientCharacter_mk

set_option autoImplicit false
open OAI
open OAI.SevenEighths
open OAI.SevenEighths.ConductorPresentation
open SevenEighths.FiniteFourier SevenEighths.FiniteConductor
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A] [hDedekind : IsDedekindDomain A] [hInfinite : Infinite A]
include hDedekind hInfinite
namespace OAI.SevenEighths.ConductorPresentation
theorem _root_.solution
    (M : Ideal A) [Finite (A ⧸ M)] (χ : MulChar (A ⧸ M) ℂ)
    (J : Ideal (A ⧸ M)) (hJ : FactorsThroughIdeal χ J) :
    ∃ (K : Ideal A) (φ : MulChar (A ⧸ K) ℂ),
      M ≤ K ∧ J.comap (Ideal.Quotient.mk M) ≤ K ∧ K ≠ ⊥ ∧
      IsPrimitiveOnIdeals φ ∧ K.cardQuot ≤ (J.comap (Ideal.Quotient.mk M)).cardQuot ∧
      ∀ a : A, χ (Ideal.Quotient.mk M a) =
        if IsUnit (Ideal.Quotient.mk M a) then φ (Ideal.Quotient.mk K a) else 0 := by
  obtain ⟨I, ψ, hJI, hψ, hprimitive, hmaximal, hnorm, hmask⟩ :=
    exists_primitive_residue_quotient_above_with_norm_and_mask M χ J hJ
  refine ⟨I.comap (Ideal.Quotient.mk M), quotientCharacter M I ψ,
    source_le_comap M I, Ideal.comap_mono hJI, comap_ne_bot M I,
    primitive_quotientCharacter M I ψ hprimitive, hnorm, ?_⟩
  intro a
  simpa only [quotientCharacter_mk] using hmask (Ideal.Quotient.mk M a)
end OAI.SevenEighths.ConductorPresentation
