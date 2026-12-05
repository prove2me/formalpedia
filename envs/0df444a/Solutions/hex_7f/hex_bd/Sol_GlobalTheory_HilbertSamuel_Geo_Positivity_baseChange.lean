-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Geo.Positivity.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:00.709111+00:00
-- url     : https://prove2.me/submissions/05049d88-e640-4327-a500-d39368dc9353

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Theorems.hex_51.hex_6a.Thm_GlobalTheory_PosBaseChange_isNef_baseChange
import Theorems.hex_f5.hex_26.Thm_GlobalTheory_PosBaseChange_isBig_baseChange
import Theorems.hex_b6.hex_c3.Thm_GlobalTheory_HilbertSamuel_Geo_isNef_baseChange
import Theorems.hex_55.hex_c6.Thm_GlobalTheory_HilbertSamuel_Geo_isBig_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Geo
variable {F : Type} [Field F] [NumberField F] (G : Geo F) (E : Type) [Field E] [NumberField E] [Algebra F E]
variable {G}
namespace GlobalTheory.HilbertSamuel.Geo
namespace Positivity
theorem _root_.solution (h : G.Positivity) : (G.baseChange E).Positivity :=
  ⟨h.bir.baseChange G.geom.alg.variety E, G.isNef_baseChange E h.nef, G.isBig_baseChange E h.big⟩
end Positivity
end GlobalTheory.HilbertSamuel.Geo
