-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.sum_normSq_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:56.683866+00:00
-- url     : https://prove2.me/submissions/f3dc516f-df66-4c7c-9212-9703403805c8

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L)
namespace PositivityTheory.RL.Fock.Heis
theorem _root_.solution {c : L → ℂ} (hc : c ≠ 0) : 0 < ∑ l, normSq (c l) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hc
  exact Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨l, Finset.mem_univ _, normSq_pos.2 hl⟩
end PositivityTheory.RL.Fock.Heis
