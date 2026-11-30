-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.rat_succAbove_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:51:14.806368+00:00
-- url     : https://prove2.me/submissions/21beefcb-f519-48bd-aca2-08b55eacbc2f

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution {m : ℕ} (x : Fin (m + 2) → G) :
    rat (x ∘ (0 : Fin (m + 2)).succAbove) = fun i => rat x i.succ := by
  funext i
  simp only [rat, Function.comp_apply, Fin.succAbove_zero, Fin.succ_castSucc]
end PositivityTheory.KB.SimplicialChains
