-- Prove2me | solution 2 for P2M_GlobalTheory_HilbertSamuel_Geo_isSmooth__Tw_9aadc21d25e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:03.943621+00:00
-- url     : https://prove2.me/submissions/603408b9-9536-4077-8f2b-51c687b08939

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Theorems.hex_15.hex_b4.Thm_GlobalTheory_Adelic_HermSys_isSmooth_weight
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ENNReal
open GlobalTheory GlobalTheory.HilbertSamuel
open GlobalTheory.Adelic
open GlobalTheory.HilbertSamuel.Geo
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
namespace GlobalTheory.HilbertSamuel.Geo
theorem _root_.solution (m : ℤ) {σ : F →+* ℂ} (R : AnRead G.str σ G.D) : (G.φTw m σ).IsSmooth R :=
  (G.second.isSmooth_weight _ _ R).tens ((G.isSmooth_weight _ _ R).zpow m)
end GlobalTheory.HilbertSamuel.Geo
