-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.tsb_dil_aZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:59:33.010341+00:00
-- url     : https://prove2.me/submissions/27e67121-95c3-4879-8949-73fba94f5bb4

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution {n : ℕ} (X : Fin n → ℝ) (t : ℝ) (a : GR n) (h : IsDil X t a) : mR a = aZ X t := by
  rw [h]
  unfold aZ
  congr 2 <;> (funext j; push_cast [Complex.ofReal_exp]; ring_nf)
end PositivityTheory.Rg.Sw.AbsSt
