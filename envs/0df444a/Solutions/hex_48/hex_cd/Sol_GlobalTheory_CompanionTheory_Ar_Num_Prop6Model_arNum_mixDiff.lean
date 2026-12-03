-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.Prop6Model.arNum_mixDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:24:17.906388+00:00
-- url     : https://prove2.me/submissions/c5a856fe-2423-446c-92fa-e77745d1b0e7

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MassFormulaConjugationAction
import Definitions.hex_7a.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DegreeEqCardToMultiset
import Definitions.hex_8c.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FractionRingRingEquiv
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_a5.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_UniformizerDivisorCycleNumberStatement
import Definitions.hex_9a.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobalStatement
import Definitions.hex_d3.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlacesStatement
import Definitions.hex_8c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelGeometricGenericNumberStatement
import Definitions.hex_fa.hex_28.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootPowerSumMixedExpansionStatement
import Definitions.hex_f1.hex_53.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumTermDiscreteValuationStatement
import Definitions.hex_ee.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsometricFamilyIntersectionEqStatement
import Definitions.hex_06.hex_25.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumHeightChangeModel
import Theorems.hex_c6.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Num_arNum_linear_arList_symm
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.Prop6Model
namespace GlobalTheory.CompanionTheory.Ar.Num.Prop6Model
theorem _root_.solution {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (I : Ideal (MRing ι ℤ) → (n : ℕ) → (Fin n → HermLine ι) → ℝ) (P : Ideal (MRing ι ℤ)) {σ : Type}
    (A A' : σ → HermLine ι) (F : MvPolynomial σ ℝ) :
    arNum I P (Sum.elim A A') (mixDiff F) = arNum I P A F - arNum I P A' F := by
  obtain ⟨hadd, hsmul, -, -, hren⟩ := arNum_linear_arList_symm.1 K ι I P (σ ⊕ σ) (Sum.elim A A')
  have h : mixDiff F = rename Sum.inl F + C (-1) * rename Sum.inr F := by
    simp [mixDiff, sub_eq_add_neg]
  rw [h, hadd, hsmul, hren, hren, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring
end GlobalTheory.CompanionTheory.Ar.Num.Prop6Model
