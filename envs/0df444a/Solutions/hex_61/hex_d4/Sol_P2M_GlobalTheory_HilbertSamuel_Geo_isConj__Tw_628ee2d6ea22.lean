-- Prove2me | solution 1 for P2M_GlobalTheory_HilbertSamuel_Geo_isConj__Tw_628ee2d6ea22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:22:08.016557+00:00
-- url     : https://prove2.me/submissions/27b47878-3133-4686-9767-9c50d9e14eba

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Theorems.hex_64.hex_3c.Thm_P2M_GlobalTheory_HilbertSamuel_Geo_isConj___295fd2e751a7
import Theorems.hex_f8.hex_38.Thm_P2M_GlobalTheory_HilbertSamuel_Geo_isConj____89e75fc5add9
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_9c.hex_9a.Thm_GlobalTheory_Weight_IsConj_zpow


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
open scoped ComplexConjugate
open GlobalTheory
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Geo
variable (G : Geo F)
namespace GlobalTheory.HilbertSamuel.Geo
theorem _root_.solution (m : ℤ) (σ : F →+* ℂ) : (G.φTw m σ).IsConj (G.φTw m (ComplexEmbedding.conjugate σ)) :=
  (G.isConj_φ₂ σ).tens ((G.isConj_φ σ).zpow m)
end GlobalTheory.HilbertSamuel.Geo
