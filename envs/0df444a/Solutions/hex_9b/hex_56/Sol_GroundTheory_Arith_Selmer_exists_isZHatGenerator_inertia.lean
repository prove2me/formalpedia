-- Prove2me | solution 1 for GroundTheory.Arith.Selmer.exists_isZHatGenerator_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:08:44.865893+00:00
-- url     : https://prove2.me/submissions/d2b82bcd-7e87-44e2-b604-b894c7581bd9

import Mathlib
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_f2.hex_4c.Def_GroundTheory_LocalFields_WildInertia
import Definitions.hex_9b.hex_2d.Def_GroundTheory_ArithmeticGeometry_SelmerPairing_Unramified
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_a7.hex_20.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_continuous_proj
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_f9.hex_bf.Thm_GroundTheory_LocalField_dense_zpowers_ofAdd_one
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
attribute [local simp] GroundTheory.ProfCoh.Supernatural.exp_ofNat
attribute [local simp] GroundTheory.ProfCoh.Supernatural.ofNat_one
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Selmer
open CategoryTheory CategoryTheory.Limits MonoidalCategory GroundTheory.ProfCoh
universe u
open GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.Arith.Selmer
theorem _root_.solution :
    ∃ σ : Gal(Ω/K) ⧸ inertiaGroup K Ω, IsZHatGenerator σ := by
  have hker : (unramifiedDegree K Ω).ker = inertiaGroup K Ω := ker_unramifiedDegree
  let e : Gal(Ω/K) ⧸ inertiaGroup K Ω →* Multiplicative ℤ̂ :=
    QuotientGroup.lift (inertiaGroup K Ω) (unramifiedDegree K Ω) hker.ge
  have he : ∀ g : Gal(Ω/K), e (g : Gal(Ω/K) ⧸ inertiaGroup K Ω) = unramifiedDegree K Ω g :=
    fun g => rfl
  have hinj : Function.Injective e := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [he] at hq
      rw [QuotientGroup.eq_one_iff, ← hker]
      exact hq
  have hsurj : Function.Surjective e := fun z => by
    obtain ⟨g, hg⟩ := unramifiedDegree_surjective (K := K) (Ω := Ω) z
    exact ⟨g, hg⟩
  have hcont : Continuous e :=
    (QuotientGroup.isQuotientMap_mk (inertiaGroup K Ω)).continuous_iff.2
      continuous_unramifiedDegree
  let E : Gal(Ω/K) ⧸ inertiaGroup K Ω ≃* Multiplicative ℤ̂ := MulEquiv.ofBijective e ⟨hinj, hsurj⟩
  let h : Gal(Ω/K) ⧸ inertiaGroup K Ω ≃ₜ Multiplicative ℤ̂ :=
    Continuous.homeoOfEquivCompactToT2 (f := E.toEquiv) hcont
  refine ⟨E.symm (Multiplicative.ofAdd 1), ⟨?_, fun n hn => ?_⟩⟩
  · have himg : (Subgroup.zpowers (E.symm (Multiplicative.ofAdd 1)) : Set _) =
        h.symm '' (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ̂)) : Set (Multiplicative ℤ̂)) := by
      ext q
      simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_image]
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨Multiplicative.ofAdd 1 ^ m, ⟨m, rfl⟩, by change E.symm _ = _; rw [map_zpow]⟩
      · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
        exact ⟨m, by change _ = E.symm _; rw [map_zpow]⟩
    rw [IsTopologicalGenerator, himg]
    exact h.symm.surjective.denseRange.dense_image h.symm.continuous dense_zpowers_ofAdd_one
  · let φ : Gal(Ω/K) ⧸ inertiaGroup K Ω →* Multiplicative (ZMod n) :=
      (AddMonoidHom.toMultiplicative (ProfiniteInteger.proj ⟨n, hn⟩).toAddMonoidHom).comp
        E.toMonoidHom
    have hφ : Continuous φ :=
      continuous_ofAdd.comp ((ProfiniteInteger.continuous_proj ⟨n, hn⟩).comp
        (continuous_toAdd.comp hcont))
    refine ⟨φ, ?_, ?_⟩
    · have hk : (φ.ker : Set (Gal(Ω/K) ⧸ inertiaGroup K Ω)) = φ ⁻¹' {1} := by
        ext q
        simp [MonoidHom.mem_ker]
      rw [hk]
      exact hφ.isOpen_preimage {1} (isOpen_discrete _)
    · show Multiplicative.ofAdd (ProfiniteInteger.proj ⟨n, hn⟩
          (Multiplicative.toAdd (E (E.symm (Multiplicative.ofAdd 1))))) = _
      rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, map_one]
      rfl
end GroundTheory.Arith.Selmer
