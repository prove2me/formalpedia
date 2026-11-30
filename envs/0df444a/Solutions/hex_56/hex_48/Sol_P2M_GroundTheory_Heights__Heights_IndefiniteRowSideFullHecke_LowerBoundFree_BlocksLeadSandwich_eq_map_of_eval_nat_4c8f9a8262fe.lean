-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eq_map_of_eval_nat_4c8f9a8262fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:50:45.039581+00:00
-- url     : https://prove2.me/submissions/c5502351-c4cc-44ee-a66d-8ff3c0c045fd

import Mathlib
import Definitions.hex_12.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlocksLeadSandwich
import Definitions.hex_ae.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEventualPolyLine
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_ac.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlocksLeadSandwich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.BlocksLeadSandwich
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.BlocksLeadSandwich
theorem _root_.solution {Q : Polynomial ℚ} {r : Polynomial ℝ}
    (h : ∀ t : ℕ, ((Q.eval (t : ℚ) : ℚ) : ℝ) = r.eval (t : ℝ)) : r = Q.map (algebraMap ℚ ℝ) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)))
  rintro _ ⟨t, rfl⟩
  show _ = _
  have ht : (t : ℝ) = algebraMap ℚ ℝ (t : ℚ) := by simp
  rw [← h t, ht, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  simp
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.BlocksLeadSandwich
