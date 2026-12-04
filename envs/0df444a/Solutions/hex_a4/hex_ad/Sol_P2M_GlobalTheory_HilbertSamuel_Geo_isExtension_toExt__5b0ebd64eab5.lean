-- Prove2me | solution 1 for P2M_GlobalTheory_HilbertSamuel_Geo_isExtension_toExt__5b0ebd64eab5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:42:44.648306+00:00
-- url     : https://prove2.me/submissions/6e8a1fae-e5b5-42f7-8ef2-c8397e8b0d2e

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_9c.hex_85.Thm_GlobalTheory_Vanishing_isExtension_pullChart_top
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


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
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Geo
variable (G : Geo F) (E : Type) [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HilbertSamuel.Geo
theorem _root_.solution (j : ℕ) : IsExtension (G.toExt₂ E j) :=
  isExtension_pullChart_top (G.isPullback_fst E) (isLB_tw (isLB_tens G.K.isLB G.isLB₂) G.isLB _)
    (isLB_tw (isLB_tens (G.baseChange E).K.isLB (G.baseChange E).isLB₂) (G.baseChange E).isLB _)
    (G.chartAdj₂ E j) G.geom.alg.variety.proj (G.baseChange E).geom.alg.variety.proj
end GlobalTheory.HilbertSamuel.Geo
