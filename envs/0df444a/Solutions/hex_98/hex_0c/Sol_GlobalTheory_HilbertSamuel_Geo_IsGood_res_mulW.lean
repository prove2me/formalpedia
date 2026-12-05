-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Geo.IsGood.res_mulW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:56:25.793062+00:00
-- url     : https://prove2.me/submissions/1f8fbd9c-e5b9-46a8-ad75-8ef5269ecc69

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_HilbertSamuel_Geo_mulW_apply
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_Vanishing_Res_mulSec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable (s : Fin G.D → Fin G.N → F)
variable {G s} (hs : G.IsGood s)
namespace GlobalTheory.HilbertSamuel.Geo
namespace IsGood
theorem _root_.solution (j : ℕ) (u : Fin G.N → F) (m : G.Sec j) :
    hs.res (j + 1) (G.mulW j u m) = mulSecOn G.isLB₂ G.isLB (G.comb u) (Nat.cast_succ j).symm (hs.res j m) := by
  rw [mulW_apply]
  exact Res_mulSec _ _ _ _ _ _ _ _ _ _ _ m
end IsGood
end GlobalTheory.HilbertSamuel.Geo
