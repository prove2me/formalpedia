-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsOk.exists_quot_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:47:53.691058+00:00
-- url     : https://prove2.me/submissions/9bbdc171-0192-44aa-9b7c-59d0cacc71f7

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_63.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtends
import Definitions.hex_01.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtendsStatement
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusEmbeddingLieInjectiveStatement
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_53.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorusLieSub
import Theorems.hex_7f.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_TsOk_exists_local_quot
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_11.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_ringHom_ext_ZU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht (torusFst ringHom_ext_ZU)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsOk
namespace GlobalTheory.CompanionTheory.Ar.TsOk
theorem _root_.solution {O K : Type} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    (hO : ¬ IsField O) (G : Over (Sp O)) [GrpObj G] (GK : Over (Sp K)) [GrpObj GK] (φ : GK.left ⟶ G.left)
    (hG : IsSemiAbelian G) (h : IsGrpPullback GK G (spMap (algebraMap O K)) φ)
    (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (i : splitTorus (Sp K) X ⟶ GK) [IsMonHom i] [Mono i]
    (MT : LieModel (splitTorus (Sp K) X) (𝟙 _) (X →+ K)) (hMT : IsCocharLie MT)
    {E : Type} [AddCommGroup E] [Module O E] (M : LieModel G (𝟙 _) E) (e : E) (δ : X →+ O)
    (he : M.Lifts (algebraMap O K) φ e (MT.pt ((algebraMap O K).toAddMonoidHom.comp δ) ≫ i))
    (a : O) (ha : a ≠ 0) (y : E) (hy : a • y = e) (P : Ideal O) (hPm : P.IsMaximal) (χ : X) :
    ∃ s n : O, s ∉ P ∧ a * n = s * δ χ := by
  have hP : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPm hO
  have hle : P.primeCompl ≤ nonZeroDivisors O := P.primeCompl_le_nonZeroDivisors
  let c : Localization.AtPrime P →+* K := IsLocalization.lift (M := P.primeCompl) (g := algebraMap O K)
    fun s => IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero (hle s.2)
      (IsFractionRing.injective O K (h0.trans (map_zero _).symm))
  have hc : c.comp (algebraMap O (Localization.AtPrime P)) = algebraMap O K := IsLocalization.lift_comp _
  letI : Algebra (Localization.AtPrime P) K := c.toAlgebra
  have hcK : (algebraMap (Localization.AtPrime P) K).comp (algebraMap O (Localization.AtPrime P)) =
      algebraMap O K := hc
  haveI : IsScalarTower O (Localization.AtPrime P) K := IsScalarTower.of_algebraMap_eq' hc.symm
  haveI : IsFractionRing (Localization.AtPrime P) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl _ K
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hP _
  have hinj : Function.Injective (algebraMap O (Localization.AtPrime P)) :=
    IsLocalization.injective _ hle
  have h' : IsGrpPullback GK G (spMap ((algebraMap (Localization.AtPrime P) K).comp
      (algebraMap O (Localization.AtPrime P)))) φ := by rw [hcK]; exact h
  have he' : M.Lifts ((algebraMap (Localization.AtPrime P) K).comp (algebraMap O (Localization.AtPrime P))) φ e
      (MT.pt (((algebraMap (Localization.AtPrime P) K).comp
        (algebraMap O (Localization.AtPrime P))).toAddMonoidHom.comp δ) ≫ i) := by rw [hcK]; exact he
  obtain ⟨δT, hδT⟩ := exists_local_quot (algebraMap O (Localization.AtPrime P)) G GK φ hG h' X i MT hMT M e δ he'
    a (fun h0 => ha (hinj (h0.trans (map_zero _).symm))) y hy
  obtain ⟨⟨n, s⟩, hs⟩ := IsLocalization.surj P.primeCompl (δT χ)
  refine ⟨s, n, s.2, hinj ?_⟩
  rw [map_mul, map_mul, ← hs, ← _root_.mul_assoc, hδT χ, mul_comm]
end GlobalTheory.CompanionTheory.Ar.TsOk
