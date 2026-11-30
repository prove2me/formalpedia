-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.minor_colsB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:43:11.496622+00:00
-- url     : https://prove2.me/submissions/669e3cb2-a08c-42ca-aabe-72b7edb5dfb6

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_8d.hex_e6.Thm_PositivityTheory_Xgp_W_Swp_ca_mem
import Theorems.hex_1c.hex_76.Thm_PositivityTheory_Xgp_W_Swp_le_ca
import Theorems.hex_84.hex_ab.Thm_PositivityTheory_Xgp_W_Swp_lt_cb
import Theorems.hex_4b.hex_7f.Thm_PositivityTheory_Xgp_W_minor_swapCol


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
open PositivityTheory.Xgp.W.Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W.Swp
theorem _root_.solution (A : Matrix (Fin N) (Fin N) R) (I : Finset (Fin N)) :
    minorIJ A I (colsB N j a ca cb) = minorIJ (A.updateCol ca fun r => A r cb) I (stepCols N j a) :=
  minor_swapCol A I _ s.ca_mem s.le_ca s.lt_cb
end PositivityTheory.Xgp.W.Swp
