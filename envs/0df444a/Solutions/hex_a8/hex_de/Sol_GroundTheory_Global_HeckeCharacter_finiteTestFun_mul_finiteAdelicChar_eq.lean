-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteTestFun_mul_finiteAdelicChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:03.124304+00:00
-- url     : https://prove2.me/submissions/b084c62a-76c1-428a-aa4e-895727c57ca8

import Mathlib
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Theorems.hex_1a.hex_54.Thm_GroundTheory_Global_HeckeCharacter_valued_inv_of_toFractionalIdeal_eq
import Theorems.hex_af.hex_42.Thm_GroundTheory_Automorphic_GodementSection_adeleSingleS_apply_of_mem
import Theorems.hex_24.hex_e8.Thm_GroundTheory_Automorphic_GodementSection_adeleSingleS_apply_of_notMem
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_awayPart
import Theorems.hex_5f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteAdele_local_awayIntegral
import Theorems.hex_19.hex_b6.Thm_GroundTheory_Automorphic_GodementSection_mem_awayIntegral
import Theorems.hex_ad.hex_ac.Thm_GroundTheory_Automorphic_GodementSection_partAt_mul_awayPart
import Theorems.hex_8a.hex_d4.Thm_GroundTheory_Automorphic_GodementSection_toIdele_ofFinite_partAt
import Theorems.hex_7d.hex_82.Thm_GroundTheory_Global_HeckeCharacter_condExp_eq_zero
import Theorems.hex_bb.hex_df.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_eq_zero
import Theorems.hex_76.hex_e3.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_eq_one
import Theorems.hex_83.hex_32.Thm_GroundTheory_Global_HeckeCharacter_mem_conductorPrimes
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_addChar_map_finsetSum
import Theorems.hex_7b.hex_52.Thm_GroundTheory_Global_finiteAdelicChar_eq_one_of_mem
import Theorems.hex_f1.hex_de.Thm_GroundTheory_Global_finiteAdelicChar_finiteAdeleSingleAdd
import Theorems.hex_6f.hex_1a.Thm_GroundTheory_Global_mem_localInvDifferent_iff_valued
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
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
variable {χ}
variable (χ)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {δ : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hδ : toFractionalIdeal (ofFinite δ) = idealUnit χ.conductor χ.conductor_ne_bot * differentUnit)
    (x : FiniteAdeleRing (𝓞 K) K) :
    χ.finiteTestFun x *
        (finiteAdelicChar K (x * ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K)) : ℂ) =
      (∏ v : χ.conductorPrimes, χ.finiteTest v.1 (x v.1) *
          (localAdelicChar K v.1
            (((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v.1 * x v.1) : ℂ)) *
        (awayIntegral χ.conductorPrimes : Set (FiniteAdeleRing (𝓞 K) K)).indicator 1 x := by
  classical
  set S := χ.conductorPrimes with hSdef
  set e : FiniteAdeleRing (𝓞 K) K := ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K)
    with hedef
  by_cases hx : x ∈ awayIntegral S
  · rw [Set.indicator_of_mem (SetLike.mem_coe.2 hx), Pi.one_apply, mul_one]
    have hxv : ∀ w ∉ S, Valued.v (x w) ≤ 1 := fun w hw ↦
      (mem_adicCompletionIntegers _ _ _).1 (mem_awayIntegral.1 hx w hw)
    have hf : χ.finiteTestFun x = ∏ v : S, χ.finiteTest v.1 (x v.1) := by
      rw [finiteTestFun, Finset.prod_coe_sort S (fun v : HeightOneSpectrum (𝓞 K) ↦ χ.finiteTest v (x v))]
      refine finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ ?_
      by_contra hwS
      exact hw (χ.finiteTest_eq_one (fun h ↦ hwS (χ.mem_conductorPrimes.2 h)) (hxv w hwS))
    set a : (v : S) → v.1.adicCompletion K := fun v ↦ (x * e) v.1 with hadef
    have hr : x * e - GroundTheory.Automorphic.GodementSection.adeleSingleS S a ∈ finiteInvDifferent K := by
      intro w
      change (x * e) w - GroundTheory.Automorphic.GodementSection.adeleSingleS S a w ∈ localInvDifferent w
      by_cases hw : w ∈ S
      · rw [GroundTheory.Automorphic.GodementSection.adeleSingleS_apply_of_mem S a ⟨w, hw⟩, sub_self]
        exact zero_mem _
      · rw [GroundTheory.Automorphic.GodementSection.adeleSingleS_apply_of_notMem S a hw, sub_zero,
          mem_localInvDifferent_iff_valued]
        change Valued.v (x w * e w) ≤ exp (differentExp w)
        rw [map_mul, hedef, valued_inv_of_toFractionalIdeal_eq hδ w,
          χ.condExp_eq_zero fun h ↦ hw (χ.mem_conductorPrimes.2 h), zero_add]
        calc Valued.v (x w) * exp (differentExp w) ≤ 1 * exp (differentExp w) := by
              gcongr
              exact hxv w hw
          _ = exp (differentExp w) := one_mul _
    have hψc : finiteAdelicChar K (x * e) = ∏ v : S, localAdelicChar K v.1 (e v.1 * x v.1) := by
      have hsplit : x * e = GroundTheory.Automorphic.GodementSection.adeleSingleS S a +
          (x * e - GroundTheory.Automorphic.GodementSection.adeleSingleS S a) := by abel
      rw [hsplit, AddChar.map_add_eq_mul, finiteAdelicChar_eq_one_of_mem hr, mul_one]
      change finiteAdelicChar K (∑ v : S, finiteAdeleSingleAdd v.1 (a v)) = _
      rw [addChar_map_finsetSum]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [finiteAdelicChar_finiteAdeleSingleAdd]
      change localAdelicChar K v.1 (x v.1 * e v.1) = _
      rw [mul_comm]
    have hψ : (finiteAdelicChar K (x * e) : ℂ) =
        ∏ v : S, (localAdelicChar K v.1 (e v.1 * x v.1) : ℂ) := by
      rw [hψc]
      exact map_prod Circle.coeHom _ _
    rw [hf, hψ, ← Finset.prod_mul_distrib]
  · rw [Set.indicator_of_notMem (fun h ↦ hx (SetLike.mem_coe.1 h)), mul_zero]
    obtain ⟨w, hw, hxw⟩ : ∃ w ∉ S, x w ∉ w.adicCompletionIntegers K := by
      by_contra h
      push Not at h
      exact hx (mem_awayIntegral.2 h)
    rw [mem_adicCompletionIntegers, not_le] at hxw
    rw [χ.finiteTestFun_eq_zero hxw, zero_mul]
end GroundTheory.Global.HeckeCharacter
