-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.sum_pi_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:47.943509+00:00
-- url     : https://prove2.me/submissions/fdd9dedd-961d-447d-a8ff-bb860604afca

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (S0 : Finset α)
    (w : ι → α → ℝ) (Q : α → Prop) [DecidablePred Q] :
    ∑ t ∈ Fintype.piFinset (fun _ : ι => S0), (if ∀ i, Q (t i) then ∏ i, w i (t i) else 0) =
      ∏ i, ∑ a ∈ S0.filter Q, w i a := by
  have hpt : ∀ t : ι → α, (if ∀ i, Q (t i) then ∏ i, w i (t i) else 0) =
      ∏ i, (if Q (t i) then w i (t i) else 0) := by
    intro t
    by_cases hq : ∀ i, Q (t i)
    · rw [if_pos hq]; exact Finset.prod_congr rfl fun i _ => by rw [if_pos (hq i)]
    · rw [if_neg hq]
      push Not at hq
      obtain ⟨i, hi⟩ := hq
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])
  rw [Finset.sum_congr rfl fun t _ => hpt t]
  rw [← Finset.prod_univ_sum (fun _ => S0) (fun i a => if Q a then w i a else 0)]
  exact Finset.prod_congr rfl fun i _ => by rw [Finset.sum_filter]
end Formalism.MainNotions.N.LocalShareBounds
