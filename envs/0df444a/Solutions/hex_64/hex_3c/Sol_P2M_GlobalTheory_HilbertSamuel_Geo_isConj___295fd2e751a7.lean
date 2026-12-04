-- Prove2me | solution 1 for P2M_GlobalTheory_HilbertSamuel_Geo_isConj___295fd2e751a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:19:32.867676+00:00
-- url     : https://prove2.me/submissions/31e1ce2a-c30d-4f5e-b073-adbc6eb2e0d6

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Theorems.hex_58.hex_54.Thm_GlobalTheory_Adelic_HermSys_isConj_weight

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
theorem _root_.solution (σ : F →+* ℂ) : (G.φ σ).IsConj (G.φ (ComplexEmbedding.conjugate σ)) :=
  G.isConj_weight _ _ G.conj σ
end GlobalTheory.HilbertSamuel.Geo
