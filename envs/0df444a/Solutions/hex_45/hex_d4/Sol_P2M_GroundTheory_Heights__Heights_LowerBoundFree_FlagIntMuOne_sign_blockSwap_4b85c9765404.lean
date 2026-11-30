-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_sign_blockSwap_4b85c9765404
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:20:39.821279+00:00
-- url     : https://prove2.me/submissions/4fe1568d-0bd7-4a61-a973-7b84ffd9840e

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Theorems.hex_20.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_eq_pow_39ce17027315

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
theorem _root_.solution (j m : ℕ) : Equiv.Perm.sign (blockSwap j m) = (-1) ^ (j * m) := by
  rw [blockSwap_eq_pow, map_pow, sign_finRotate, ← pow_mul]
  have h : (j + m - 1) * m = j * m + (m * (m - 1)) := by
    cases m with
    | zero => simp
    | succ n => rw [show j + (n + 1) - 1 = j + n by omega, Nat.add_sub_cancel]; ring
  rw [h, pow_add, (Nat.even_mul_pred_self m).neg_one_pow, mul_one]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
