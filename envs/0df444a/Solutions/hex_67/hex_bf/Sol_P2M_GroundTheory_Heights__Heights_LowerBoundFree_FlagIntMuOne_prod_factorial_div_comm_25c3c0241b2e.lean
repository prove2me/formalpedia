-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_prod_factorial_div_comm_25c3c0241b2e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:44.572292+00:00
-- url     : https://prove2.me/submissions/edea7409-148b-4be8-8a08-6c21ea74c10a

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (j m : ℕ) :
    ∏ i : Fin m, ((i : ℕ).factorial : ℚ) / ((j + i : ℕ).factorial : ℚ) =
      ∏ i : Fin j, ((i : ℕ).factorial : ℚ) / ((m + i : ℕ).factorial : ℚ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => ((i.factorial : ℕ) : ℚ) / ((j + i : ℕ).factorial : ℚ)) m,
    Fin.prod_univ_eq_prod_range (fun i => ((i.factorial : ℕ) : ℚ) / ((m + i : ℕ).factorial : ℚ)) j,
    prod_div_distrib, prod_div_distrib,
    div_eq_div_iff (prod_ne_zero_iff.mpr fun i _ => by positivity)
      (prod_ne_zero_iff.mpr fun i _ => by positivity)]
  have h1 := prod_range_add (fun i => ((i.factorial : ℕ) : ℚ)) m j
  have h2 := prod_range_add (fun i => ((i.factorial : ℕ) : ℚ)) j m
  rw [Nat.add_comm m j] at h1
  rw [← h1.symm.trans h2]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
