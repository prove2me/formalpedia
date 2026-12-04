-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers.Lifts.of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:17.89309+00:00
-- url     : https://prove2.me/submissions/0d077184-e6c4-44c7-984e-f7ac7252ac7e

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopRankPowers
import Theorems.hex_db.hex_6d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RadicalPowers_LocalHyp_of_meanHyp
import Theorems.hex_7b.hex_57.Thm_GlobalTheory_HilbertSamuel_Data_Hyp_meanHyp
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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
variable {F : Type} [Field F] [NumberField F] (X : Data F)
variable (E : Type) [Field E] [NumberField E] [Algebra F E]
variable {E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
namespace Lifts
theorem _root_.solution (h : Lifts) (hX : X.Hyp) {s : Fin X.D → Fin X.N → E} (hs : IsChosen X E s) :
    (∀ (τ : E →+* ℂ) (a : ℕ) (ha : a ≤ (X.baseChange E).a₀),
      ExtensionBound τ hs.good (X.T - a) ∧ LiftBound (X := X.baseChange E) τ hs.good X.beta 1 ha) ∧ Ranks X hs.good :=
  h F X _ _ (.of_meanHyp hX.meanHyp) E s hs
end Lifts
end GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
