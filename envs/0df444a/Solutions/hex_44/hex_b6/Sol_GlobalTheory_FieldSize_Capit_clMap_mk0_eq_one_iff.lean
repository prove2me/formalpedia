-- Prove2me | solution 1 for GlobalTheory.FieldSize.Capit.clMap_mk0_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:28.167737+00:00
-- url     : https://prove2.me/submissions/b767fd6e-2910-45cc-8455-3a8f11e7e6af

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.Capit
namespace GlobalTheory.FieldSize.Capit
theorem _root_.solution {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B]
    [IsDedekindDomain B] (ψ : A →+* B) (hψ : Function.Injective ψ) (I : (Ideal A)⁰) :
    clMap ψ hψ (ClassGroup.mk0 I) = 1 ↔ (I.1.map ψ).IsPrincipal := by
  letI := ψ.toAlgebra
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hψ
  change ClassGroup.extendedHom A B (ClassGroup.mk0 I) = 1 ↔ _
  rw [ClassGroup.extendedHom_mk0]
  exact ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal A B I).2
end GlobalTheory.FieldSize.Capit
