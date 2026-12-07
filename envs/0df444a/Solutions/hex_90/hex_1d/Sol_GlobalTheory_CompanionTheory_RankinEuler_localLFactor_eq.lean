-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinEuler.localLFactor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:33.865815+00:00
-- url     : https://prove2.me/submissions/e05adc46-1662-4255-a6e8-2e790b3b34a1

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicSecond
import Theorems.hex_e9.hex_0b.Thm_GlobalTheory_CompanionTheory_RankinEuler_partialTerm_apply
import Theorems.hex_6c.hex_ad.Thm_GlobalTheory_CompanionTheory_RankinEuler_valued_unifUnit
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_07.hex_b6.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_apply
import Theorems.hex_8c.hex_8b.Thm_GroundTheory_Global_HeckeCharacter_coeff_asIdeal_eq_toIdele
import Theorems.hex_37.hex_4c.Thm_GroundTheory_Global_HeckeCharacter_isUnramifiedChar_localChar_iff
import Theorems.hex_6d.hex_50.Thm_GroundTheory_Global_heightOneSpectrum_eq_of_dvd
import Theorems.hex_dd.hex_eb.Thm_GroundTheory_Global_residueCard_adicCompletion
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar partialLFunction)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinEuler
namespace GlobalTheory.CompanionTheory.RankinEuler
theorem _root_.solution (c : HeckeCharacter ℚ) (S : Finset Pl) (s : ℂ) {v : Pl} (hv : v ∉ S)
    (hu : IsUnramifiedChar (localChar c v)) :
    localLFactor (localChar c v) s = (1 - partialTerm c S s v.asIdeal)⁻¹ := by
  have hnd : ¬ v.asIdeal ∣ c.conductor := (c.isUnramifiedChar_localChar_iff v).1 hu
  have hS : ∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal := fun w hw h =>
    hv (heightOneSpectrum_eq_of_dvd h ▸ hw)
  rw [localLFactor_of_isUnramified hu, partialTerm_apply, if_pos hS,
    HeckeCharacter.coeffTerm_apply, c.coeff_asIdeal_eq_toIdele hnd (valued_unifUnit v),
    residueCard_adicCompletion, Complex.cpow_neg, div_eq_mul_inv]
  rfl
end GlobalTheory.CompanionTheory.RankinEuler
