-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigRank.finrank_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:57.313731+00:00
-- url     : https://prove2.me/submissions/722e9c0e-cf77-4e3b-bfa7-1705366a44d8

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraSide
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigRank
namespace GlobalTheory.CompanionTheory.Ar.EigRank
theorem _root_.solution {K V O : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (ev : V ≃ₗ[K] (Fin n → K))
    (r : O → (V →ₗ[K] V)) (χ : O → K) :
    Module.finrank K (⨅ a, LinearMap.ker
      ((ev.toLinearMap ∘ₗ r a ∘ₗ ev.symm.toLinearMap) - χ a • LinearMap.id) : Submodule K (Fin n → K)) =
    Module.finrank K (⨅ a, LinearMap.ker (r a - χ a • LinearMap.id) : Submodule K V) := by
  have heq : (⨅ a, LinearMap.ker
      ((ev.toLinearMap ∘ₗ r a ∘ₗ ev.symm.toLinearMap) - χ a • LinearMap.id) : Submodule K (Fin n → K)) =
      (⨅ a, LinearMap.ker (r a - χ a • LinearMap.id) : Submodule K V).map (ev : V →ₗ[K] (Fin n → K)) := by
    ext c
    rw [Submodule.mem_map_equiv]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, sub_eq_zero]
    refine forall_congr' fun a => ?_
    constructor
    · intro h
      apply ev.injective
      rw [h, map_smul, LinearEquiv.apply_symm_apply]
    · intro h
      rw [h, map_smul, LinearEquiv.apply_symm_apply]
  rw [heq, LinearEquiv.finrank_map_eq]
end GlobalTheory.CompanionTheory.Ar.EigRank
