-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.a_mem_win
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:09:35.969781+00:00
-- url     : https://prove2.me/submissions/66214649-bf2a-4175-a7f2-539ebeada9fa

import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution : X.L.a ∈ X.winA := by
  unfold flipOneThree.Inst.winA
  rw [Finset.mem_Icc]
  refine ⟨le_rfl, Nat.le_floor ?_⟩
  have h1 : (0 : ℝ) ≤ (X.L.a : ℝ) / (X.L.k * X.L.Y) := by
    have hk : (0 : ℝ) ≤ X.L.k := by
      show (0 : ℝ) ≤ (X.L.m : ℝ) + 1
      positivity
    have := hS.Y1
    positivity
  linarith [hS.xa0]
end Formalism.MainNotions.G.GramWindowAlt
