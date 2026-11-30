-- Prove2me | solution 1 for GlobalTheory.AbelianLocusCover.isPullback_fraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:25:37.241133+00:00
-- url     : https://prove2.me/submissions/7d182d50-a074-4bba-8a91-37934b825aed

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleAndSurjectiveOfDensePartMonoFiniteEtale
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.AbelianLocusCover
namespace GlobalTheory.AbelianLocusCover
theorem _root_.solution {O O₁ F F₁ : Type} [CommRing O] [CommRing O₁] [Field F] [Field F₁]
    [Algebra O F] [IsFractionRing O F] [Algebra O₁ F₁] [IsFractionRing O₁ F₁] (b : O →+* O₁) (k : F →+* F₁)
    (h : (algebraMap O₁ F₁).comp b = k.comp (algebraMap O F))
    (hd : ∀ x : F₁, ∃ (y : O₁) (z : O), z ≠ 0 ∧ x * algebraMap O₁ F₁ (b z) = algebraMap O₁ F₁ y) :
    IsPullback (spMap (algebraMap O₁ F₁)) (spMap k) (spMap b) (spMap (algebraMap O F)) := by
  have : IsDomain O := (IsFractionRing.injective O F).isDomain _
  have h2 : IsLocalization ((nonZeroDivisors O).map b) F₁ := by
    refine ⟨⟨?_, fun x => ?_, fun {x y} hxy => ⟨1, by rw [IsFractionRing.injective O₁ F₁ hxy]⟩⟩⟩
    · rintro ⟨_, z, hz, rfl⟩
      refine IsUnit.mk0 _ ?_
      have e : algebraMap O₁ F₁ (b z) = k (algebraMap O F z) := congrArg (fun f => f z) h
      show algebraMap O₁ F₁ (b z) ≠ 0
      rw [e, map_ne_zero]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz
    · obtain ⟨y, z, hz, e⟩ := hd x
      exact ⟨⟨y, ⟨b z, z, mem_nonZeroDivisors_of_ne_zero hz, rfl⟩⟩, e⟩
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization b k h.symm (nonZeroDivisors O))
end GlobalTheory.AbelianLocusCover
