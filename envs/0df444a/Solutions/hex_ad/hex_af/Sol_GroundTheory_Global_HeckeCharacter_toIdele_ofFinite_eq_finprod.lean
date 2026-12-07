-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.toIdele_ofFinite_eq_finprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:54.296589+00:00
-- url     : https://prove2.me/submissions/d47f2da3-b84d-47f3-ad68-75f590b079a8

import Mathlib
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Theorems.hex_db.hex_d0.Thm_GroundTheory_Global_HeckeCharacter_mem_units_of_isIntegralUnitAt
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_awayPart
import Theorems.hex_5f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteAdele_local_awayIntegral
import Theorems.hex_19.hex_b6.Thm_GroundTheory_Automorphic_GodementSection_mem_awayIntegral
import Theorems.hex_ad.hex_ac.Thm_GroundTheory_Automorphic_GodementSection_partAt_mul_awayPart
import Theorems.hex_8a.hex_d4.Thm_GroundTheory_Automorphic_GodementSection_toIdele_ofFinite_partAt
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Global_HeckeCharacter_localComponent_eq_one_of_not_dvd
import Theorems.hex_01.hex_09.Thm_GroundTheory_Global_IdeleGroup_mem_finiteLevel
import Theorems.hex_be.hex_27.Thm_GroundTheory_Global_finite_setOf_not_isIntegralUnitAt
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero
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
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (χ.toIdele (ofFinite b) : ℂ) = ∏ᶠ v, (χ.localComponent v (finiteComponent v b) : ℂ) := by
  classical
  set T : Finset (HeightOneSpectrum (𝓞 K)) :=
    ((finite_setOf_not_isIntegralUnitAt b).union χ.finite_setOf_dvd_conductor).toFinset with hTdef
  have hT : ∀ w ∉ T, IsIntegralUnitAt b w ∧ ¬ w.asIdeal ∣ χ.conductor := by
    intro w hw
    rw [hTdef, Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    exact ⟨not_not.1 hw.1, hw.2⟩
  have haway : χ.toIdele (ofFinite (awayPart T b)) = 1 := by
    have hmem : awayPart T b ∈ idealLevel χ.conductor := by
      rw [idealLevel, mem_finiteLevel]
      intro w
      rw [finiteComponent_awayPart]
      split_ifs with hw
      · exact one_mem _
      · obtain ⟨h1, h2⟩ := hT w hw
        rw [multiplicity_eq_zero.2 h2, unitsLevel_zero]
        exact mem_units_of_isIntegralUnitAt h1
    exact χ.map_idealLevel_conductor_le_ker (Subgroup.mem_map_of_mem ofFinite hmem)
  conv_lhs => rw [← partAt_mul_awayPart T b]
  rw [map_mul, map_mul, haway, mul_one, toIdele_ofFinite_partAt]
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
  by_contra hvT
  apply hv
  obtain ⟨h1, h2⟩ := hT v hvT
  change (χ.localComponent v (finiteComponent v b) : ℂ) = 1
  rw [χ.localComponent_eq_one_of_not_dvd h2 (mem_units_of_isIntegralUnitAt h1), Circle.coe_one]
end GroundTheory.Global.HeckeCharacter
