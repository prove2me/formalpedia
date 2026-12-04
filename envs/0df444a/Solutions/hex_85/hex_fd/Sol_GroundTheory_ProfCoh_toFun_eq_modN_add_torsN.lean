-- Prove2me | solution 1 for GroundTheory.ProfCoh.toFun_eq_modN_add_torsN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:58.45058+00:00
-- url     : https://prove2.me/submissions/36b4d4f6-1c3a-4993-a3e8-4a7f27a5f331

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
import Theorems.hex_ea.hex_0b.Thm_GroundTheory_ProfCoh_coe_kummerTorsHom_apply
import Theorems.hex_89.hex_83.Thm_GroundTheory_ProfCoh_kummerModNHom_injective
import Theorems.hex_15.hex_74.Thm_GroundTheory_ProfCoh_kummerTorsHom_surjective
import Theorems.hex_ab.hex_cc.Thm_GroundTheory_ProfCoh_kummerTorsHom_eq_zero_iff
import Theorems.hex_af.hex_0e.Thm_GroundTheory_ProfCoh_kummerTorsHom_cohomologyConj
import Theorems.hex_3c.hex_1a.Thm_GroundTheory_ProfCoh_kummerModNHom_cohomologyConj
import Theorems.hex_ad.hex_52.Thm_GroundTheory_ProfCoh_conjActionOf_smul
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_e5.hex_f0.Thm_GroundTheory_ProfCoh_coe_invariantsConj_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8e.hex_a0.Thm_GroundTheory_ProfCoh_coe_torsNRep_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_ad.hex_3b.Thm_GroundTheory_ProfCoh_modNRep_mk
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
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
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_invariantsConj_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_torsNRep_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.modNRep_mk
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


attribute [local simp] GroundTheory.ProfCoh.coe_kummerTorsHom_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] [CompactSpace N] {Γ : Type*} [Group Γ] (π : G →* Γ)
  (hπ : Function.Surjective π) (hker : π.ker ≤ N)
variable {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {l : ℕ} {f : T ⟶ O} {w : f ≫ (l • 𝟙 O) = 0} (hS : (ShortComplex.mk f (l • 𝟙 O) w).ShortExact)
include hS
namespace GroundTheory.ProfCoh
theorem _root_.solution (d : AdditiveFunction.{u} l Γ) (i : ℕ)
    [Finite (ModN (cohomology (Rep.res N.subtype O) i) l)]
    [Finite (TorsN (cohomology (Rep.res N.subtype O) (i + 1)) l)]
    {X : Type u} [AddCommGroup X] [Module (ZMod l) X] [Finite X] (ρX : Representation (ZMod l) Γ X)
    (e : X ≃+ cohomology (Rep.res N.subtype T) (i + 1))
    (he : ∀ (g : G) (x : X), e (ρX (π g) x) = (cohomologyConj T N (i + 1) g).hom (e x)) :
    d.toFun X ρX =
      (letI := conjActionOf N π hπ hker O i;
        d.toFun (ModN (cohomology (Rep.res N.subtype O) i) l)
          (modNRep Γ (cohomology (Rep.res N.subtype O) i) l)) +
      (letI := conjActionOf N π hπ hker O (i + 1);
        d.toFun (TorsN (cohomology (Rep.res N.subtype O) (i + 1)) l)
          (torsNRep Γ (cohomology (Rep.res N.subtype O) (i + 1)) l)) := by
  let := conjActionOf N π hπ hker O i
  let := conjActionOf N π hπ hker O (i + 1)
  have he' : ∀ (g : G) (y : cohomology (Rep.res N.subtype T) (i + 1)),
      e.symm ((cohomologyConj T N (i + 1) g).hom y) = ρX (π g) (e.symm y) := fun g y => by
    apply e.injective
    rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let φ : ModN (cohomology (Rep.res N.subtype O) i) l →ₗ[ZMod l] X :=
    ((e.symm.toAddMonoidHom).comp (kummerModNHom N hS i)).toZModLinearMap l
  let ψ : X →ₗ[ZMod l] TorsN (cohomology (Rep.res N.subtype O) (i + 1)) l :=
    ((kummerTorsHom N hS (i + 1)).comp e.toAddMonoidHom).toZModLinearMap l
  refine d.additive _ ρX _ φ ψ ⟨fun γ y => ?_⟩ ⟨fun γ x => ?_⟩ ?_ ?_ ?_
  · obtain ⟨g, rfl⟩ := hπ γ
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      change e.symm (kummerModNHom N hS i (Submodule.Quotient.mk (π g • y))) =
        ρX (π g) (e.symm (kummerModNHom N hS i (Submodule.Quotient.mk y)))
      rw [conjActionOf_smul, kummerModNHom_cohomologyConj, he']
  · obtain ⟨g, rfl⟩ := hπ γ
    apply Subtype.ext
    change ((kummerTorsHom N hS (i + 1) (e (ρX (π g) x)) : TorsN _ l) :
        cohomology (Rep.res N.subtype O) (i + 1)) =
      π g • ((kummerTorsHom N hS (i + 1) (e x) : TorsN _ l) : cohomology (Rep.res N.subtype O) (i + 1))
    rw [he, kummerTorsHom_cohomologyConj, conjActionOf_smul]
  · exact e.symm.injective.comp (kummerModNHom_injective N hS i)
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (kummerTorsHom_eq_zero_iff N hS i (e x)).1 hx
      refine ⟨y, ?_⟩
      change e.symm (kummerModNHom N hS i y) = x
      rw [hy, AddEquiv.symm_apply_apply]
    · rintro ⟨y, rfl⟩
      change kummerTorsHom N hS (i + 1) (e (e.symm (kummerModNHom N hS i y))) = 0
      rw [AddEquiv.apply_symm_apply]
      exact (kummerTorsHom_eq_zero_iff N hS i _).2 ⟨y, rfl⟩
  · intro z
    obtain ⟨x, hx⟩ := kummerTorsHom_surjective N hS (i + 1) z
    exact ⟨e.symm x, by
      change kummerTorsHom N hS (i + 1) (e (e.symm x)) = z
      rw [AddEquiv.apply_symm_apply, hx]⟩
end GroundTheory.ProfCoh
