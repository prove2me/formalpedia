-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.cols_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:35:01.460227+00:00
-- url     : https://prove2.me/submissions/5e815162-e94d-4e96-8c61-5f87b906c6af

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_90.hex_a3.Thm_PositivityTheory_Xgp_W_mem_stepCols
import Theorems.hex_40.hex_38.Thm_PositivityTheory_Xgp_W_Swp_ca_val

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
namespace PositivityTheory.Xgp.W.Swp
theorem _root_.solution (h0 : (a : ℕ) = 0 ∨ (a : ℕ) = j) : (stepCols N j a).erase ca = ∅ := by
  ext c
  have := s.ca_val; have := s.hcb; have := s.hb; have := s.hab; have := b.2; have := s.hj
  rw [Finset.mem_erase, mem_stepCols, Ne, Fin.ext_iff]
  simp only [Finset.notMem_empty, iff_false]; omega
end PositivityTheory.Xgp.W.Swp
