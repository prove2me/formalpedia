-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.block_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:22:05.740184+00:00
-- url     : https://prove2.me/submissions/64f2760a-07a0-404f-a9b6-5bb954741e02

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_b7.hex_64.Thm_PositivityTheory_Xgp_W_Swp_same
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
theorem _root_.solution {A : Matrix (Fin N) (Fin N) R} (hA : IsBlockDiag j A) :
    IsBlockDiag j (A.updateCol ca fun r => A r cb) := fun r c h => by
  rw [updateCol_apply]
  split_ifs with e
  · exact hA r cb fun e' => h (by rw [e]; exact e'.trans s.same.symm)
  · exact hA r c h
end PositivityTheory.Xgp.W.Swp
