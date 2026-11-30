-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.farRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:07.15465+00:00
-- url     : https://prove2.me/submissions/c62ca988-27d3-4bb2-8b1e-5613794f212e

import Mathlib
import Definitions.hex_14.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SplitMul
import Definitions.hex_cd.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRight
import Theorems.hex_e9.hex_94.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_farId
import Theorems.hex_7f.hex_f6.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_farHol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : Iwa → CayleyBlocksInvertible → Mult → HolParam → FarRight := by
  intro hI hD hM _hH m n ε c t p q e sL ρ hL G _ _ _ _ _ _ Pp Γ ι s₀ Ht sec I Λ hG
  obtain ⟨σ, h1, h2, hmaj⟩ := Far.farHol hI hM hD hL hG
  refine ⟨σ, h1, h2, ?_⟩
  intro _ _ ν κ N yy QQ M hν hκ hMid z hzr g i
  exact Far.farId hD hL hG hν hκ hMid (hmaj z hzr) g (fun j => h2 (QQ j) g z hzr) i
end PositivityTheory.Rg.Sw.AbsSt
