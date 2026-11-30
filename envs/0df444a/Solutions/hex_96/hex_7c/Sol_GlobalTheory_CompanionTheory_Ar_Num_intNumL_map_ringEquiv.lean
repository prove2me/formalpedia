-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.intNumL_map_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:13.198948+00:00
-- url     : https://prove2.me/submissions/11d48af3-9154-4c53-8faf-bf1dc84cc1d1

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
import Definitions.hex_56.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IntersectionNumberFieldEquiv
import Theorems.hex_85.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_intNum_map_88effff06627


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (F F' : Type) [Field F] [Field F'] (e : F ≃+* F') (V : Ideal (MRing ι F)) (l : List (K → ℤ)), intNumL F' (V.map (MvPolynomial.map (e : F →+* F'))) l = intNumL F V l := by
  intro K _ _ ι _ F F' _ _ e V l
  exact GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GenFibNef.intNum_map e V l.get
end GlobalTheory.CompanionTheory.Ar.Num
