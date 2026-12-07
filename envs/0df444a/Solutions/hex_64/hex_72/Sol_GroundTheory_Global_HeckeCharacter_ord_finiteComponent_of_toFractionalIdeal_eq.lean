-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.ord_finiteComponent_of_toFractionalIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:16.803876+00:00
-- url     : https://prove2.me/submissions/02d32e7a-46bc-41f5-ab28-8471b48447a2

import Mathlib
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_awayPart
import Theorems.hex_5f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteAdele_local_awayIntegral
import Theorems.hex_19.hex_b6.Thm_GroundTheory_Automorphic_GodementSection_mem_awayIntegral
import Theorems.hex_ad.hex_ac.Thm_GroundTheory_Automorphic_GodementSection_partAt_mul_awayPart
import Theorems.hex_8a.hex_d4.Thm_GroundTheory_Automorphic_GodementSection_toIdele_ofFinite_partAt
import Theorems.hex_a6.hex_bb.Thm_GroundTheory_Global_HeckeCharacter_valued_of_toFractionalIdeal_eq
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
import Theorems.hex_9b.hex_3e.Thm_GroundTheory_Global_valued_eq_exp_neg_ord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar adeleAtS awayIntegral mem_awayIntegral
  integral_finiteAdele_local_awayIntegral haarS partAt awayPart partAt_mul_awayPart
  toIdele_ofFinite_partAt finiteComponent_awayPart)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ}
variable (χ)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {δ : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hδ : toFractionalIdeal (ofFinite δ) = idealUnit χ.conductor χ.conductor_ne_bot * differentUnit)
    (v : HeightOneSpectrum (𝓞 K)) :
    ord ((finiteComponent v δ : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      χ.condExp v + differentExp v := by
  have h1 := χ.valued_of_toFractionalIdeal_eq hδ v
  rw [← coe_finiteComponent, valued_eq_exp_neg_ord (Units.ne_zero _), exp_inj] at h1
  omega
end GroundTheory.Global.HeckeCharacter
