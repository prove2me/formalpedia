-- Prove2me | solution 1 for GlobalTheory.GenFinEtField.finrank_app_eq_residueDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:48:48.518679+00:00
-- url     : https://prove2.me/submissions/a3eb2dad-1388-4f10-a069-116a0b7bafb0

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_6d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAwayOfIsAlgebraicOfFiniteType
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeAwayMulOfFiniteType
import Definitions.hex_83.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleAwayOfIsAlgebraic
import Definitions.hex_3a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageEqOfFiniteAppLE
import Definitions.hex_04.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLEInjectiveOfGenericPointMap
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicAppLE
import Definitions.hex_11.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleFiniteFreeNbhd
import Theorems.hex_4e.hex_15.Thm_GlobalTheory_ProjFin_isFractionRing_evaluation
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option autoImplicit false
open GlobalTheory GlobalTheory.GenFinEtField
namespace GlobalTheory.GenFinEtField
theorem _root_.solution {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (h : f (genericPoint Y) = genericPoint X) {U : X.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen (f ⁻¹ᵁ U)) (hxU₀ : genericPoint X ∈ U) :
    letI := (f.app U).hom.toAlgebra
    Module.finrank Γ(X, U) Γ(Y, f ⁻¹ᵁ U) = f.residueDegree (genericPoint Y) := by
  have hxU : f (genericPoint Y) ∈ U := h ▸ hxU₀
  letI := (f.app U).hom.toAlgebra
  letI := (X.evaluation U _ hxU).hom.toAlgebra
  letI : Algebra Γ(Y, f ⁻¹ᵁ U) (Y.residueField (genericPoint Y)) :=
    (Y.evaluation (f ⁻¹ᵁ U) _ hxU).hom.toAlgebra
  letI := (f.residueFieldMap (genericPoint Y)).hom.toAlgebra
  letI : Algebra Γ(X, U) (Y.residueField (genericPoint Y)) :=
    (f.app U ≫ Y.evaluation (f ⁻¹ᵁ U) _ hxU).hom.toAlgebra
  haveI : IsScalarTower Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Y.residueField (genericPoint Y)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower Γ(X, U) (X.residueField (f (genericPoint Y)))
      (Y.residueField (genericPoint Y)) :=
    IsScalarTower.of_algebraMap_eq' congr($(Scheme.evaluation_naturality f _ hxU).hom).symm
  haveI := GlobalTheory.ProjFin.isFractionRing_evaluation X hU h hxU
  haveI := GlobalTheory.ProjFin.isFractionRing_evaluation Y hU' rfl hxU
  exact (IsFractionRing.finrank_eq Γ(X, U) (X.residueField (f (genericPoint Y)))
    Γ(Y, f ⁻¹ᵁ U) (Y.residueField (genericPoint Y))).symm
end GlobalTheory.GenFinEtField
