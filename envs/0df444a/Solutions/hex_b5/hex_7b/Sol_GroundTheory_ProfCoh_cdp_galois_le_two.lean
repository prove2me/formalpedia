-- Prove2me | solution 1 for GroundTheory.ProfCoh.cdp_galois_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:43:06.193983+00:00
-- url     : https://prove2.me/submissions/92c1aebc-35e6-4edc-81c5-86568897fb7b

import Mathlib
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Theorems.hex_3f.hex_9e.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_three_rootsOfUnity
import Theorems.hex_8b.hex_58.Thm_GroundTheory_ProfCoh_apply_eq_of_isProPGroup
import Theorems.hex_15.hex_d5.Thm_GroundTheory_ProfCoh_nonempty_zmod_addEquiv_rootsOfUnity
import Theorems.hex_1b.hex_9e.Thm_GroundTheory_GroupCoh_IsTateDelta_comp
import Theorems.hex_a9.hex_df.Thm_GroundTheory_GroupCoh_IsTateDelta_ext
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_2d.hex_13.Thm_GroundTheory_ProfCoh_cdp_eq_of_isProSylow
import Theorems.hex_9b.hex_00.Thm_GroundTheory_ProfCoh_cdp_le_iff_of_isProPGroup
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_a5.hex_36.Thm_GroundTheory_ProfCoh_exists_cohomologyResLE_eq
import Theorems.hex_4f.hex_12.Thm_GroundTheory_ProfCoh_exists_isProSylow
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
variable (K Ksep) [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.ProfCoh
local instance {n : ℕ} (W : Subgroup Gal(Ksep/K)) : IsDiscreteRep (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n)) := isDiscreteRep_res_subtype _ _
theorem _root_.solution {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0) :
    cdp ℓ Gal(Ksep/K) ≤ 2 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, hP⟩ := exists_isProSylow (G := Gal(Ksep/K)) (p := ℓ)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.1.isCompact
  rw [← cdp_eq_of_isProSylow hℓ hP]
  change cdp ℓ P ≤ ((2 : ℕ) : ℕ∞)
  rw [cdp_le_iff_of_isProPGroup hℓ hP.2.1 2]

  have hμ : Subsingleton (cohomology (Rep.res P.subtype (galRootsOfUnity.{0} K Ksep ℓ)) 3) := by
    suffices h : ∀ x : cohomology (Rep.res P.subtype (galRootsOfUnity.{0} K Ksep ℓ)) 3, x = 0 from
      ⟨fun x y => (h x).trans (h y).symm⟩
    intro x
    obtain ⟨U, hU, hPU, y, rfl⟩ := exists_cohomologyResLE_eq (galRootsOfUnity.{0} K Ksep ℓ) hP.1 3 x
    have := subsingleton_cohomology_three_rootsOfUnity K Ksep hℓK ⟨U, hU⟩
    rw [Subsingleton.elim y 0, map_zero]

  obtain ⟨e⟩ := nonempty_zmod_addEquiv_rootsOfUnity K Ksep hℓ hℓK
  have hfix : ∀ (σ : P) (x : Additive (rootsOfUnity ℓ Ksep)),
      (Rep.res P.subtype (galRootsOfUnity.{0} K Ksep ℓ)).ρ σ x = x := by
    intro σ x
    refine congrArg Additive.ofMul (Subtype.ext (Units.ext ?_))
    refine apply_eq_of_isProPGroup hℓ hP.2.1 σ.2 ?_
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity ℓ _).1 (Additive.toMul x).2, Units.val_one]
  let ψ : Rep.trivial (ULift.{0} ℤ) P (ULift.{0} (ZMod ℓ)) ⟶
      Rep.res P.subtype (galRootsOfUnity.{0} K Ksep ℓ) :=
    Rep.ofHom ⟨(uliftIntLinearEquivAddHom _ _).symm
      (e.toAddMonoidHom.comp (AddEquiv.ulift : ULift.{0} (ZMod ℓ) ≃+ ZMod ℓ).toAddMonoidHom),
      fun σ => LinearMap.ext fun x => (hfix σ _).symm⟩
  let ψ' : Rep.res P.subtype (galRootsOfUnity.{0} K Ksep ℓ) ⟶
      Rep.trivial (ULift.{0} ℤ) P (ULift.{0} (ZMod ℓ)) :=
    Rep.ofHom ⟨(uliftIntLinearEquivAddHom _ _).symm
      ((AddEquiv.ulift : ULift.{0} (ZMod ℓ) ≃+ ZMod ℓ).symm.toAddMonoidHom.comp e.symm.toAddMonoidHom),
      fun σ => LinearMap.ext fun x => by
        change ULift.up (e.symm ((Rep.res P.subtype (galRootsOfUnity.{0} K Ksep ℓ)).ρ σ x)) =
          ULift.up (e.symm x)
        rw [hfix]⟩
  have hcomp : ψ ≫ ψ' = 𝟙 _ := by
    ext x
    change e.symm (e x.down) = x.down
    exact e.symm_apply_apply x.down
  have hinj : Function.Injective (cohomologyMap ψ 3).hom := fun x y h => by
    have h' := congrArg (cohomologyMap ψ' 3).hom h
    rwa [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← cohomologyMap_comp, hcomp,
      cohomologyMap_id, ModuleCat.id_apply, ModuleCat.id_apply] at h'
  exact hinj.subsingleton
end GroundTheory.ProfCoh
