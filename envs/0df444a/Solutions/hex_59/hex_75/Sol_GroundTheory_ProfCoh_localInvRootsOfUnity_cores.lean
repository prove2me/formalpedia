-- Prove2me | solution 1 for GroundTheory.ProfCoh.localInvRootsOfUnity_cores
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:22:10.225628+00:00
-- url     : https://prove2.me/submissions/86e0f6af-4fc7-4908-84b7-a6cbd72eea3e

import Theorems.hex_78.hex_e9.Thm_GroundTheory_ProfCoh_ClassFormation_exists_inv_eq
import Theorems.hex_df.hex_da.Thm_GroundTheory_ProfCoh_ClassFormation_inv_injective
import Theorems.hex_22.hex_55.Thm_GroundTheory_ProfCoh_relIndex_ne_zero_of_isOpen
import Theorems.hex_71.hex_c8.Thm_GroundTheory_ProfCoh_coindUnit_comp_coindTrace
import Theorems.hex_c5.hex_be.Thm_GroundTheory_ProfCoh_coindUnit_comp_coindEvalOne
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
import Theorems.hex_f0.hex_3f.Thm_GroundTheory_ProfCoh_cohomologyResLE_eq_cohomologyRes_comp
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_3c.hex_35.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_InjectiveCohomologyMapKummerSeqOpenFTwo
import Theorems.hex_58.hex_7a.Thm_GroundTheory_ProfCoh_cohomologyCoresLE_cohomologyMap
import Theorems.hex_c1.hex_20.Thm_GroundTheory_ProfCoh_zmodToQZ_localInvRootsOfUnity
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.InjectiveKummerSupport
section
namespace GroundTheory.ProfCoh.InjectiveKummerSupport
open CategoryTheory Limits Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G)
section Corestriction

variable (A : Rep.{u} k G) [IsDiscreteRep A]

theorem cohomologyRes_eq_coindUnit_shapiroMap (n : ℕ) :
    cohomologyRes A (U : Subgroup G) n =
      cohomologyMap (coindUnit (U : Subgroup G) A) n ≫
        shapiroMap U (Rep.res (U : Subgroup G).subtype A) n := by
  rw [← cohomologyMapAlong_id_eq_cohomologyMap, shapiroMap, ← cohomologyMapAlong_comp]
  erw [coindUnit_comp_coindEvalOne]
  rfl

omit [CompactSpace G] in
private theorem cohomologyMap_nsmul {B : Rep.{u} k G} [IsDiscreteRep B] (f : A ⟶ B) (m n : ℕ) :
    cohomologyMap (m • f) n = m • cohomologyMap f n := by
  have h : cochainsMap (m • f) = m • cochainsMap f := by
    induction m with
    | zero =>
      rw [zero_smul, zero_smul]
      exact cochainsMap_zero
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul, ← ih]
      ext i c : 3
      rfl
  rw [cohomologyMap, h]
  exact (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map_nsmul

theorem cohomologyRes_comp_cohomologyCores (n : ℕ) :
    cohomologyRes A (U : Subgroup G) n ≫ cohomologyCores U A n = (U : Subgroup G).index • 𝟙 _ := by
  rw [cohomologyRes_eq_coindUnit_shapiroMap, cohomologyCores, Category.assoc, IsIso.hom_inv_id_assoc,
    ← cohomologyMap_comp, coindUnit_comp_coindTrace, cohomologyMap_nsmul, cohomologyMap_id]


end Corestriction

end GroundTheory.ProfCoh.InjectiveKummerSupport
end
section
namespace GroundTheory.ProfCoh.InjectiveKummerSupport
open CategoryTheory
universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section SubgroupOf

variable {U V : Subgroup G} (h : V ≤ U) (A : Rep.{u} k G)

variable [IsDiscreteRep A]

@[reassoc]
theorem cohomologyMapAlong_resSubgroupOfHom_comp (n : ℕ) :
    cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n ≫
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
        (continuous_subgroupOfEquivOfLe h) (resSubgroupOfInvHom h A) n = 𝟙 _ := by
  rw [← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_eq_id _ _ (by ext; rfl) (fun _ => rfl) n


end SubgroupOf
variable [CompactSpace G] (C : Rep.{u} k G) [IsDiscreteRep C]

theorem cohomologyCoresLE_eq {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyCoresLE C h n =
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).toMonoidHom
          (continuous_subgroupOfEquivOfLe _) (resSubgroupOfInvHom _ C) n ≫
        cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) n :=
  rfl

theorem cohomologyResLE_comp_cohomologyCoresLE {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyResLE C (show (V : Subgroup G) ≤ U from h) n ≫ cohomologyCoresLE C h n =
      (V : Subgroup G).relIndex U • 𝟙 _ := by
  rw [cohomologyResLE_eq_cohomologyRes_comp, cohomologyCoresLE, Category.assoc,
    cohomologyMapAlong_resSubgroupOfHom_comp_assoc]
  exact cohomologyRes_comp_cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) n

theorem cohomologyCoresLE_cohomologyResLE {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ)
    (x : cohomology (Rep.res (U : Subgroup G).subtype C) n) :
    (cohomologyCoresLE C h n).hom ((cohomologyResLE C (show (V : Subgroup G) ≤ U from h) n).hom x) =
      (V : Subgroup G).relIndex U • x := by
  have := congrArg (fun φ => φ.hom x) (cohomologyResLE_comp_cohomologyCoresLE C h n)
  simpa using this


end GroundTheory.ProfCoh.InjectiveKummerSupport
end
section
open GroundTheory.ProfCoh.InjectiveKummerSupport
namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace QZ
private theorem p2mInjectiveMkNsmul (n : ℕ) (q : ℚ) : mk (n • q) = n • mk q := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, mk_add, ih, succ_nsmul]

private theorem p2mInjectiveExistsNsmul {n : ℕ} (hn : n ≠ 0) (x : QZ) : ∃ y : QZ, n • y = x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (toAddCircle x)
  refine ⟨mk (r / n), ?_⟩
  rw [← p2mInjectiveMkNsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
  change toAddCircle.symm (r : AddCircle (1 : ℚ)) = x
  rw [show ((r : AddCircle (1 : ℚ))) = toAddCircle x from hr]
  exact toAddCircle.symm_apply_apply x

end QZ

namespace PreClassFormation

variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)

private theorem p2mInjectiveResCompatibility (x : H2Open C U) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom
        ((cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x)) =
      F.inv V ((cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x) := by
  rw [cohomologyCoresLE_cohomologyResLE, map_nsmul, F.inv_res U V hVU x]

omit [CompactSpace G] in

private theorem p2mInjectiveResEq (hVinj : Function.Injective (F.inv V)) {x : H2Open C V}
    {y : H2Open C U} (hy : (V : Subgroup G).relIndex U • F.inv U y = F.inv V x) :
    (cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom y = x :=
  hVinj (by rw [F.inv_res U V hVU y, hy])

private theorem p2mInjectiveOf (hVinj : Function.Injective (F.inv V)) {x : H2Open C V}
    (hx : ∃ y : H2Open C U, (V : Subgroup G).relIndex U • F.inv U y = F.inv V x) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom x) = F.inv V x := by
  obtain ⟨y, hy⟩ := hx
  rw [← F.p2mInjectiveResEq hVU hVinj hy]
  exact F.p2mInjectiveResCompatibility hVU y

end PreClassFormation

namespace ClassFormation

variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)

include F in

private theorem p2mInjectiveSurj :
    Function.Surjective (cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom := by
  intro x
  obtain ⟨q, hq⟩ := QZ.p2mInjectiveExistsNsmul (relIndex_ne_zero_of_isOpen V.isOpen (U : Subgroup G))
    (F.inv V x)
  obtain ⟨y, rfl⟩ := F.exists_inv_eq U q
  exact ⟨y, F.toPreClassFormation.p2mInjectiveResEq hVU (F.inv_injective V) hq⟩

private theorem p2mInjectiveInv (x : H2Open C V) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom x) = F.inv V x := by
  obtain ⟨y, rfl⟩ := F.p2mInjectiveSurj hVU x
  exact F.toPreClassFormation.p2mInjectiveResCompatibility hVU y

end ClassFormation


end GroundTheory.ProfCoh
end
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
attribute [local irreducible] localClassFormationOfIsSepClosure
variable {K Ksep}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hn : (n : K) ≠ 0) (U V : OpenSubgroup Gal(Ksep/K)) (h : V ≤ U)
    (x : cohomology (Rep.res (V : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep n)) 2) :
    localInvRootsOfUnity hn U (cohomologyCoresLE (galRootsOfUnity.{0} K Ksep n) h 2 x) =
      localInvRootsOfUnity hn V x := by
  have : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  apply zmodToQZ_injective
  rw [zmodToQZ_localInvRootsOfUnity, zmodToQZ_localInvRootsOfUnity]
  exact (congrArg ((localClassFormationOfIsSepClosure K Ksep).inv U)
      (cohomologyCoresLE_cohomologyMap (kummerSequence K Ksep n).f h 2 x).symm).trans
    (ClassFormation.p2mInjectiveInv _ h _)
end GroundTheory.ProfCoh
