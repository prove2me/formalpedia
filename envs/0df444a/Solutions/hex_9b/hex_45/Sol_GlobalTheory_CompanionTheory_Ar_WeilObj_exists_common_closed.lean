-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilObj.exists_common_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:49.05617+00:00
-- url     : https://prove2.me/submissions/b407ac31-7b31-4c47-b06e-69770c2561bc

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnitStatement
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilObj
namespace GlobalTheory.CompanionTheory.Ar.WeilObj
theorem _root_.solution : ∀ (Ω k K : Type) [Field Ω] [Field k] [Field K] (i : Ω →+* k) (i' : Ω →+* K),
    ∃ (M : Type) (_ : Field M) (_ : IsAlgClosed M) (j : k →+* M) (j' : K →+* M), j.comp i = j'.comp i' := by
  intro Ω k K _ _ _ i i'
  letI := i.toAlgebra
  letI := i'.toAlgebra
  haveI : Nontrivial (TensorProduct Ω k K) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct Ω k K)
  letI : Field (TensorProduct Ω k K ⧸ m) := Ideal.Quotient.field m
  let q : TensorProduct Ω k K →+* AlgebraicClosure (TensorProduct Ω k K ⧸ m) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk m)
  refine ⟨AlgebraicClosure (TensorProduct Ω k K ⧸ m), inferInstance, inferInstance,
    q.comp Algebra.TensorProduct.includeLeftRingHom, q.comp (Algebra.TensorProduct.includeRight.toRingHom), ?_⟩
  ext a
  simp only [RingHom.comp_apply]
  congr 1
  show (i a) ⊗ₜ[Ω] (1 : K) = (1 : k) ⊗ₜ[Ω] (i' a)
  rw [show i a = a • (1 : k) from (Algebra.algebraMap_eq_smul_one a),
    show i' a = a • (1 : K) from (Algebra.algebraMap_eq_smul_one a), TensorProduct.smul_tmul]
end GlobalTheory.CompanionTheory.Ar.WeilObj
