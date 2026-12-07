-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.localEpsilon_half_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:37.411323+00:00
-- url     : https://prove2.me/submissions/cc7c65c8-1490-476a-8a90-ab47e094b00d

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_4d.hex_af.Thm_GroundTheory_Global_addCharConductor_localAdelicChar
import Theorems.hex_37.hex_4c.Thm_GroundTheory_Global_HeckeCharacter_isUnramifiedChar_localChar_iff
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_fa.hex_39.Thm_GroundTheory_LocalField_localEpsilon_of_isUnramified
import Theorems.hex_32.hex_d9.Thm_GroundTheory_LocalField_quasiChar_apply_of_isUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar continuous_localChar)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (hv : ¬ v.asIdeal ∣ χ.conductor) (a : (v.adicCompletion K)ˣ)
    (ha : ord (a : v.adicCompletion K) = differentExp v) :
    localEpsilon (localChar χ v) (localAdelicChar K v) (1 / 2) = (χ.localComponent v a : ℂ) := by
  have hu := (χ.isUnramifiedChar_localChar_iff v).2 hv
  rw [localEpsilon_of_isUnramified hu, addCharConductor_localAdelicChar, sub_self, mul_zero,
    Complex.cpow_zero, mul_one, ← coe_localChar, quasiChar_apply_of_isUnramified hu a, ha, neg_neg,
    Units.val_zpow_eq_zpow_val]
end GroundTheory.Global.HeckeCharacter
