-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyCores_H0Iso_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:31.989878+00:00
-- url     : https://prove2.me/submissions/df53cf53-6e6f-4f0e-832b-0f8579463467

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_f5.hex_d4.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
import Mathlib
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_53.hex_a6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolNorm
import Theorems.hex_3d.hex_53.Thm_GroundTheory_ProfCoh_contCharComp_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_18.hex_3f.Thm_GroundTheory_ProfCoh_coe_coe_invariantsToQuotient
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_48.hex_c7.Thm_GroundTheory_ProfCoh_coe_unitsInvariant
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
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
namespace GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits groupCohomology
universe u
section General
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [TopologicalSpace G] [IsTopologicalGroup G] in

private theorem p2mKummer_shortComplex_exact_of_forall_exists (S : ShortComplex (Rep.{u} k G))
    (h : ∀ x₂ : S.X₂, S.g.hom x₂ = 0 → ∃ x₁ : S.X₁, S.f.hom x₁ = x₂) : S.Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)),
    ShortComplex.moduleCat_exact_iff]
  exact h
omit [TopologicalSpace G] [IsTopologicalGroup G] in

private theorem p2mKummer_nsmul_id_hom_apply (A : Rep.{u} k G) (m : ℕ) (x : A) : (m • 𝟙 A).hom x = m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, Rep.add_hom, Representation.IntertwiningMap.coe_add,
      Pi.add_apply, ih, succ_nsmul]; rfl
@[reassoc]
private theorem p2mKummer_cocyclesIso₀_hom_comp_f (A : Rep.{u} k G) [IsDiscreteRep A] :
    (cocyclesIso₀ A).hom ≫ (shortComplexH0 A).f = (cochainsComplex A).iCycles 0 := by
  rw [cocyclesIso₀, KernelFork.mapIsoOfIsLimit_hom]
  exact (KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)
private theorem p2mKummer_shortComplexH0_f_H0Iso_hom (A : Rep.{u} k G) [IsDiscreteRep A] (y : cohomology A 0) :
    (shortComplexH0 A).f.hom ((H0Iso A).hom.hom y) =
      ((cochainsComplex A).iCycles 0).hom ((cochainsComplex A).isoHomologyπ₀.inv.hom y) :=
  congrArg (fun φ => φ.hom ((cochainsComplex A).isoHomologyπ₀.inv.hom y))
    (p2mKummer_cocyclesIso₀_hom_comp_f A)
private theorem p2mKummer_H0Iso_inv_hom_apply (A : Rep.{u} k G) [IsDiscreteRep A] (y : cohomology A 0) :
    (H0Iso A).inv.hom ((H0Iso A).hom.hom y) = y :=
  congrArg (fun φ => φ.hom y) (H0Iso A).hom_inv_id
private theorem p2mKummer_H0Iso_hom_inv_apply (A : Rep.{u} k G) [IsDiscreteRep A] (v : A.ρ.invariants) :
    (H0Iso A).hom.hom ((H0Iso A).inv.hom v) = v :=
  congrArg (fun φ => φ.hom v) (H0Iso A).inv_hom_id
private theorem p2mKummer_cohomologyMap_zero_comp_H0Iso_hom {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (f : A ⟶ B) :
    cohomologyMap f 0 ≫ (H0Iso B).hom = (H0Iso A).hom ≫ (Rep.invariantsFunctor k G).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply (ModuleCat.mono_iff_injective (shortComplexH0 B).f).1 inferInstance
  change (shortComplexH0 B).f.hom ((H0Iso B).hom.hom ((cohomologyMap f 0).hom x)) =
    (shortComplexH0 B).f.hom (((Rep.invariantsFunctor k G).map f).hom ((H0Iso A).hom.hom x))
  rw [p2mKummer_shortComplexH0_f_H0Iso_hom]
  have e1 := congrArg (fun φ => φ.hom x)
    (CochainComplex.isoHomologyπ₀_inv_naturality (cochainsMap f))
  have e2 := congrArg (fun φ => φ.hom ((cochainsComplex A).isoHomologyπ₀.inv.hom x))
    (HomologicalComplex.cyclesMap_i (cochainsMap f) 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
  change ((cochainsComplex B).iCycles 0).hom ((cochainsComplex B).isoHomologyπ₀.inv.hom
    ((HomologicalComplex.homologyMap (cochainsMap f) 0).hom x)) = _
  exact (congrArg ((cochainsComplex B).iCycles 0).hom e1).trans (e2.trans
    (congrArg ((cochainsMap f).f 0).hom (p2mKummer_shortComplexH0_f_H0Iso_hom A x).symm))
private theorem p2mKummer_cohomologyMap_zero_H0Iso_inv {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (f : A ⟶ B) (v : A.ρ.invariants) :
    (cohomologyMap f 0).hom ((H0Iso A).inv.hom v) =
      (H0Iso B).inv.hom (((Rep.invariantsFunctor k G).map f).hom v) := by
  have h := congrArg (fun φ => φ.hom ((H0Iso A).inv.hom v))
    (p2mKummer_cohomologyMap_zero_comp_H0Iso_hom f)
  change (H0Iso B).hom.hom ((cohomologyMap f 0).hom ((H0Iso A).inv.hom v)) =
    ((Rep.invariantsFunctor k G).map f).hom ((H0Iso A).hom.hom ((H0Iso A).inv.hom v)) at h
  rw [p2mKummer_H0Iso_hom_inv_apply] at h
  rw [← h, p2mKummer_H0Iso_inv_hom_apply]
section LongExact
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (hS : S.ShortExact)
private theorem p2mKummer_exists_δ_H0Iso_inv_eq (h1 : Subsingleton (cohomology S.X₂ 1)) (x : cohomology S.X₁ 1) :
    ∃ v : S.X₃.ρ.invariants, (δ hS 0 1 rfl).hom ((H0Iso S.X₃).inv.hom v) = x := by
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS 0 1 rfl) x
    (h1.elim _ _)
  exact ⟨(H0Iso S.X₃).hom.hom y,
    (congrArg (δ hS 0 1 rfl).hom (p2mKummer_H0Iso_inv_hom_apply S.X₃ y)).trans hy⟩
private theorem p2mKummer_δ_H0Iso_inv_eq_zero_iff (v : S.X₃.ρ.invariants) :
    (δ hS 0 1 rfl).hom ((H0Iso S.X₃).inv.hom v) = 0 ↔
      ∃ w : S.X₂.ρ.invariants, ((Rep.invariantsFunctor k G).map S.g).hom w = v := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₃ hS 0 1 rfl) _ h
    refine ⟨(H0Iso S.X₂).hom.hom z, ?_⟩
    have e := congrArg (fun φ => φ.hom z) (p2mKummer_cohomologyMap_zero_comp_H0Iso_hom S.g)
    change (H0Iso S.X₃).hom.hom ((cohomologyMap S.g 0).hom z) =
      ((Rep.invariantsFunctor k G).map S.g).hom ((H0Iso S.X₂).hom.hom z) at e
    rw [← e]
    exact (congrArg (H0Iso S.X₃).hom.hom hz).trans (p2mKummer_H0Iso_hom_inv_apply S.X₃ v)
  · rintro ⟨w, rfl⟩
    rw [← p2mKummer_cohomologyMap_zero_H0Iso_inv]
    exact congrArg (fun φ => φ.hom ((H0Iso S.X₂).inv.hom w)) (comp_δ hS 0 1 rfl)
include hS in

private theorem p2mKummer_cohomologyMap_f_injective_of_subsingleton (i : ℕ)
    (h : Subsingleton (cohomology S.X₃ i)) : Function.Injective (cohomologyMap S.f (i + 1)).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS i (i + 1) rfl) x
    hx
  rw [← hy, Subsingleton.elim y 0]
  exact map_zero _
include hS in

private theorem p2mKummer_exists_cohomologyMap_f_eq (i : ℕ) (y : cohomology S.X₂ i)
    (hy : (cohomologyMap S.g i).hom y = 0) : ∃ x, (cohomologyMap S.f i).hom x = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₂ hS i) y hy
private theorem p2mKummer_cohomologyMap_g_cohomologyMap_f_apply (i : ℕ) (x : cohomology S.X₁ i) :
    (cohomologyMap S.g i).hom ((cohomologyMap S.f i).hom x) = 0 :=
  congrArg (fun φ => φ.hom x) (cohomologyMap_f_comp_g (S := S) i)
end LongExact
end General
end GroundTheory.ProfCoh
namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section MapAlong

private theorem p2mLocal_H0Iso_hom_cohomology_class_zero (A : Rep.{u} k G) [IsDiscreteRep A] (z : cocycles A 0) :
    (((H0Iso A).hom.hom (cohomologyπ A 0 z) : A.ρ.invariants) : A) =
      cochainOf A (cocycleι A 0 z) Fin.elim0 := by
  have h1 : (CochainComplex.isoHomologyπ₀ (cochainsComplex A)).inv.hom (cohomologyπ A 0 z) = z := by
    exact congrArg (fun φ => φ.hom z) (CochainComplex.isoHomologyπ₀ (cochainsComplex A)).hom_inv_id
  have h2 := congrArg (fun φ => φ.hom z) (p2mKummer_cocyclesIso₀_hom_comp_f A)
  change (shortComplexH0 A).f.hom ((cocyclesIso₀ A).hom.hom z) = cocycleι A 0 z at h2
  change (((cocyclesIso₀ A).hom.hom ((CochainComplex.isoHomologyπ₀ (cochainsComplex A)).inv.hom
    (cohomologyπ A 0 z)) : A.ρ.invariants) : A) = _
  rw [h1, ← h2]
  rfl

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B] (φ : H →* G)
  (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)

private theorem p2mLocal_H0Iso_hom_cohomologyMapAlong (x : cohomology A 0) :
    (((H0Iso B).hom.hom ((cohomologyMapAlong φ hφ f 0).hom x) : B.ρ.invariants) : B) =
      f.hom (((H0Iso A).hom.hom x : A.ρ.invariants) : A) := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective A 0 x
  rw [P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa, p2mLocal_H0Iso_hom_cohomology_class_zero, p2mLocal_H0Iso_hom_cohomology_class_zero,
    P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c]
  change f.hom (cochainOf A (cocycleι A 0 z) (⇑φ ∘ Fin.elim0)) = _
  rw [Subsingleton.elim (⇑φ ∘ Fin.elim0) Fin.elim0]

end MapAlong
end GroundTheory.ProfCoh
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_coe_invariantsToQuotient
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_unitsInvariant
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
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


attribute [local simp] GroundTheory.ProfCoh.contCharComp_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (U : OpenSubgroup G) (A : Rep.{0} k G)
variable [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : (Rep.res (U : Subgroup G).subtype A).ρ.invariants) :
    (cohomologyCores U A 0).hom ((H0Iso (Rep.res (U : Subgroup G).subtype A)).inv.hom a) =
      (H0Iso A).inv.hom (invariantsNorm U A a) := by
  have hs : (shapiroMap U (Rep.res (U : Subgroup G).subtype A) 0).hom
      ((H0Iso (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A))).inv.hom
        (coindConst U A a)) = (H0Iso (Rep.res (U : Subgroup G).subtype A)).inv.hom a := by
    have e := p2mLocal_H0Iso_hom_cohomologyMapAlong (U : Subgroup G).subtype (continuous_subgroup_subtype _)
      (coindEvalOne (U : Subgroup G) (Rep.res (U : Subgroup G).subtype A))
      ((H0Iso (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A))).inv.hom
        (coindConst U A a))
    rw [p2mKummer_H0Iso_hom_inv_apply] at e
    rw [← p2mKummer_H0Iso_inv_hom_apply (Rep.res (U : Subgroup G).subtype A)
      ((shapiroMap U (Rep.res (U : Subgroup G).subtype A) 0).hom _)]
    congr 1
    exact Subtype.ext e
  rw [← hs]
  have hinv : ∀ x, (inv (shapiroMap U (Rep.res (U : Subgroup G).subtype A) 0)).hom
      ((shapiroMap U (Rep.res (U : Subgroup G).subtype A) 0).hom x) = x := fun x => by
    rw [← ModuleCat.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply]
  change (cohomologyMap (coindTrace (U : Subgroup G) A) 0).hom
    ((inv (shapiroMap U (Rep.res (U : Subgroup G).subtype A) 0)).hom
      ((shapiroMap U (Rep.res (U : Subgroup G).subtype A) 0).hom _)) = _
  rw [hinv, p2mKummer_cohomologyMap_zero_H0Iso_inv]
  rfl
end GroundTheory.ProfCoh
