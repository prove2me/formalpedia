-- Prove2me | solution 1 for PositivityTheory.Xgn.StratumGenericTorsion.exists_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:51:12.3626+00:00
-- url     : https://prove2.me/submissions/19937553-f91a-4456-ab56-b3d3d82c95f3

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_88.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusExtensionFinite
import Definitions.hex_2b.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbPartBaseChange
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionMulCardToricTorsion
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_2c.hex_5a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_StratumGenericTorsionPoints
import Theorems.hex_f2.hex_41.Thm_PositivityTheory_Xgn_StratumGenericTorsion_exists_ext
import Theorems.hex_31.hex_04.Thm_PositivityTheory_Xgn_StratumGenericTorsion_card_point
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_TorsionRat_comp_injective
import Theorems.hex_89.hex_f0.Thm_GlobalTheory_TorsionRat_exists_finset_over
import Theorems.hex_e4.hex_23.Thm_GlobalTheory_TorsionRat_sp_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.StratumGenericTorsion
namespace PositivityTheory.Xgn.StratumGenericTorsion
theorem _root_.solution {S : Scheme.{0}} (G : Over S) [GrpObj G] (hG : IsSemiAbelian G) (g : ℕ)
    (dG : SmoothOfRelativeDimension g G.hom) (K : Type) [Field K] [CharZero K] (x : Sp K ⟶ S)
    (τ : TorusExtension ((Over.pullback x).obj G)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K'), FiniteDimensional K K' ∧
      ∀ y : Sp K' ⟶ S, y = spMap (algebraMap K K') ≫ x →
        ∃ (τ' : TorusExtension ((Over.pullback y).obj G)) (m : ℕ) (P : Fin m → (Over.mk y ⟶ G)),
          Function.Injective P ∧ (∀ i, P i ^ 2 = 1) ∧ m * 2 ^ rk τ' = 2 ^ (2 * g) := by
  let F := AlgebraicClosure K
  haveI := hG.smooth
  obtain ⟨τF, hτF⟩ := exists_ext G x τ (algebraMap K F)
  have hc := card_point G hG g dG F (by exact_mod_cast (two_ne_zero : (2 : F) ≠ 0)) _ τF
  rw [hτF] at hc
  have hne : Nat.card {p : Over.mk (spMap (algebraMap K F) ≫ x) ⟶ G // p ^ 2 = 1} ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact (pow_ne_zero _ two_ne_zero) hc.symm
  haveI := Nat.finite_of_card_ne_zero hne
  let u := (Finite.equivFin {p : Over.mk (spMap (algebraMap K F) ≫ x) ⟶ G // p ^ 2 = 1}).symm
  choose T hT using fun j => GlobalTheory.TorsionRat.exists_finset_over G x (u j).1
  let s : Set F := ⋃ j, (T j : Set F)
  haveI : Finite s := (Set.finite_iUnion fun j => (T j).finite_toSet).to_subtype
  let L := IntermediateField.adjoin K s
  refine ⟨L, inferInstance, inferInstance,
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ?_⟩
  rintro y rfl
  obtain ⟨τ', hτ'⟩ := exists_ext G x τ (algebraMap K L)
  choose P hP using fun j =>
    hT j L ((Set.subset_iUnion (fun j => (T j : Set F)) j).trans (IntermediateField.subset_adjoin _ _))
  let c₀ : Over.mk (spMap (algebraMap K F) ≫ x) ⟶ Over.mk (spMap (algebraMap K L) ≫ x) :=
    Over.homMk (spMap (algebraMap L F)) (by
      change spMap (algebraMap L F) ≫ spMap (algebraMap K L) ≫ x = spMap (algebraMap K F) ≫ x
      rw [← Category.assoc, GlobalTheory.TorsionRat.sp_comp]
      rfl)
  have hc₀ : ∀ j, c₀ ≫ P j = (u j).1 := fun j => Over.OverMorphism.ext (hP j)
  refine ⟨τ', _, P, fun a b h => u.injective (Subtype.ext ?_), fun j => ?_, ?_⟩
  · rw [← hc₀, ← hc₀, h]
  · refine GlobalTheory.TorsionRat.comp_injective (algebraMap L F) c₀ rfl ?_
    rw [MonObj.comp_pow, hc₀, (u j).2, MonObj.comp_one]
  · rw [hτ']
    exact hc
end PositivityTheory.Xgn.StratumGenericTorsion
