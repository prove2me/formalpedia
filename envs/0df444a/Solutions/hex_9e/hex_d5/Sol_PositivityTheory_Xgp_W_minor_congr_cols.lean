-- Prove2me | solution 1 for PositivityTheory.Xgp.W.minor_congr_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:15.256261+00:00
-- url     : https://prove2.me/submissions/c7110fc1-6ee6-4606-8964-5ba1c01be212

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W
theorem _root_.solution {A B : Matrix (Fin N) (Fin N) R} (I J : Finset (Fin N))
    (h : ∀ r, ∀ c ∈ J, A r c = B r c) : minorIJ A I J = minorIJ B I J := by
  unfold minorIJ
  split_ifs with e
  · congr 1
    ext x y
    exact h _ _ (Finset.orderEmbOfFin_mem _ _ _)
  · rfl
end PositivityTheory.Xgp.W
