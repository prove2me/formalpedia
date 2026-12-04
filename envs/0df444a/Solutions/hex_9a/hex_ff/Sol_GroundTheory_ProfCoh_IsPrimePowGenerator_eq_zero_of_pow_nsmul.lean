-- Prove2me | solution 1 for GroundTheory.ProfCoh.IsPrimePowGenerator.eq_zero_of_pow_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:21:29.28852+00:00
-- url     : https://prove2.me/submissions/3cde35d7-fd1f-4371-b196-2150588ae89b

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
import Theorems.hex_2b.hex_87.Thm_GroundTheory_ProfCoh_IsPrimePowGenerator_isZero_cohomology_of_primary
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_3b.hex_ce.Thm_GroundTheory_ProfCoh_bijective_nsmul_quotient_primarySubmodule
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_75.hex_f2.Thm_GroundTheory_ProfCoh_primarySubmodule_le_comap
import Theorems.hex_fd.hex_43.Thm_GroundTheory_ProfCoh_subQuotShortComplex_shortExact
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3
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
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {ℓ : ℕ} {σ : G}
namespace GroundTheory.ProfCoh
namespace IsPrimePowGenerator
theorem _root_.solution (hℓ : ℓ.Prime) (hσ : IsPrimePowGenerator ℓ σ)
    (A : Rep.{u} k G) [IsDiscreteRep A] (hA : IsAddTorsion A) {p : ℕ} (hp : 2 ≤ p)
    (x : cohomology A p) {n : ℕ} (hx : ℓ ^ n • x = 0) : x = 0 := by
  set W := primarySubmodule A ℓ
  have hW := primarySubmodule_le_comap A ℓ
  have hS := subQuotShortComplex_shortExact A W hW

  have hbij : Function.Bijective (ℓ • 𝟙 (subQuotShortComplex A W hW).X₃).hom := by
    have : ⇑(ℓ • 𝟙 (subQuotShortComplex A W hW).X₃).hom =
        fun y : A ⧸ W => ℓ • y := funext fun y => nsmul_id_hom_apply _ ℓ y
    rw [this]
    exact bijective_nsmul_quotient_primarySubmodule A hA hℓ
  have hiso : IsIso (ℓ • 𝟙 (subQuotShortComplex A W hW).X₃) := by
    have he : (Rep.mkIso ((ℓ • 𝟙 (subQuotShortComplex A W hW).X₃).hom.ofBijective hbij)).hom =
        ℓ • 𝟙 (subQuotShortComplex A W hW).X₃ := Rep.hom_ext rfl
    rw [← he]
    infer_instance
  have hinj : Function.Injective (cohomologyMap (ℓ • 𝟙 (subQuotShortComplex A W hW).X₃) p).hom := by
    have hH : IsIso (cohomologyMap (ℓ • 𝟙 (subQuotShortComplex A W hW).X₃) p) :=
      ⟨cohomologyMap (inv (ℓ • 𝟙 (subQuotShortComplex A W hW).X₃)) p, by
        rw [← cohomologyMap_comp, IsIso.hom_inv_id, cohomologyMap_id], by
        rw [← cohomologyMap_comp, IsIso.inv_hom_id, cohomologyMap_id]⟩
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  let x' : cohomology (subQuotShortComplex A W hW).X₂ p := x
  have hx' : ℓ ^ n • x' = 0 := hx
  have hg : (cohomologyMap (subQuotShortComplex A W hW).g p).hom x' = 0 := by
    have hpow : ∀ j : ℕ, ∀ y : cohomology (subQuotShortComplex A W hW).X₃ p, ℓ ^ j • y = 0 → y = 0 := by
      intro j
      induction j with
      | zero => intro y hy; simpa using hy
      | succ j ih =>
        intro y hy
        apply ih
        apply hinj
        rw [map_zero, cohomologyMap_nsmul_id_apply, ← mul_smul, ← pow_succ']
        exact hy
    exact hpow n _ (by rw [← map_nsmul, hx', map_zero])
  obtain ⟨y, hy'⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hS p) x' hg
  have hy : IsZero (cohomology (subQuotShortComplex A W hW).X₁ p) :=
    hσ.isZero_cohomology_of_primary hℓ _ (fun (b : (subQuotShortComplex A W hW).X₁) => by
      obtain ⟨j, hj⟩ := b.2
      exact ⟨j, Subtype.ext hj⟩) hp
  have h0 : x' = 0 := by
    rw [← hy', (ModuleCat.subsingleton_of_isZero hy).elim y 0, map_zero]
  exact h0
end IsPrimePowGenerator
end GroundTheory.ProfCoh
