-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_maxUnramifiedOutside_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:41.174372+00:00
-- url     : https://prove2.me/submissions/607adead-1036-4b8c-a099-97e0dd652a58

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Theorems.hex_cf.hex_dd.Thm_GroundTheory_ProfCoh_mem_placesOver_iff
import Theorems.hex_06.hex_5a.Thm_GroundTheory_ProfCoh_mem_sUnitsOf_iff_mem_unit
import Theorems.hex_1b.hex_72.Thm_GroundTheory_ProfCoh_sUnitsInvariantsEquiv_apply
import Theorems.hex_aa.hex_89.Thm_GroundTheory_ProfCoh_exists_of_mem_sUnitsMax
import Theorems.hex_1f.hex_7f.Thm_GroundTheory_ProfCoh_adjoin_gen_eq_top
import Theorems.hex_f7.hex_8e.Thm_GroundTheory_Global_Kummer_isUnramifiedIn_of_pow_eq
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a1.hex_b4.Thm_GroundTheory_ProfCoh_isUnramifiedOutside_iff_le_maxUnramifiedOutside
import Theorems.hex_46.hex_b6.Thm_GroundTheory_ProfCoh_isUnramifiedOutside_restrictScalars_iff
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


attribute [local simp] GroundTheory.ProfCoh.sUnitsInvariantsEquiv_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F : Type u} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
variable [IsGalois F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (hn : n ≠ 0)
    (hnS : ∀ v ∉ S, ((n : ℕ) : 𝓞 F) ∉ v.asIdeal) {y : (maxUnramifiedOutside F Ω S)ˣ}
    (hy : y ∈ sUnitsMax F Ω S) {α : Ω} (hα : α ^ n = ((y : maxUnramifiedOutside F Ω S) : Ω)) :
    α ∈ maxUnramifiedOutside F Ω S := by
  obtain ⟨L, hfin, hLle, x, hxS, rfl⟩ := exists_of_mem_sUnitsMax F Ω S hy
  have : NumberField L := NumberField.of_module_finite F L
  have hxU := (mem_sUnitsOf_iff_mem_unit S).1 hxS
  have hLu : IsUnramifiedOutside S L := (isUnramifiedOutside_iff_le_maxUnramifiedOutside S).2 hLle
  have hα' : α ^ n = algebraMap L Ω (x : L) := hα
  have hαint : IsIntegral L α := by
    refine IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_
    rw [hα']
    exact isIntegral_algebraMap
  let M : IntermediateField L Ω := IntermediateField.adjoin L {α}
  have : FiniteDimensional L M := IntermediateField.adjoin.finiteDimensional hαint
  have : NumberField M := NumberField.of_module_finite L M
  have hgen : α ^ n = algebraMap L Ω (x : L) := hα'
  have hβ : IntermediateField.AdjoinSimple.gen L α ^ n = algebraMap L M (x : L) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, IntermediateField.AdjoinSimple.coe_gen, hgen]
    rfl
  have hMu : IsUnramifiedOutside (placesOver S) M := by
    intro w hw
    refine Global.Kummer.isUnramifiedIn_of_pow_eq x hβ (adjoin_gen_eq_top L α) w ?_ ?_
    · intro hmem
      have hv : underPlace (F := F) w ∉ S := fun h => hw (mem_placesOver_iff.2 h)
      apply hnS _ hv
      change ((n : ℕ) : 𝓞 F) ∈ Ideal.comap (algebraMap (𝓞 F) (𝓞 L)) w.asIdeal
      rw [Ideal.mem_comap, map_natCast]
      exact hmem
    · rw [hxU w hw, WithZero.log_one]
      exact dvd_zero _
  have hMF := (isUnramifiedOutside_restrictScalars_iff S hLu M).2 hMu
  have : FiniteDimensional F (M.restrictScalars F) := FiniteDimensional.trans F L M
  exact le_maxUnramifiedOutside S hMF (IntermediateField.mem_adjoin_simple_self L α)
end GroundTheory.ProfCoh
