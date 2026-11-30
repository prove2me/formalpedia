-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_TopPowerDiagonal_proof_12c639aef91c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:42.178213+00:00
-- url     : https://prove2.me/submissions/f9bc6024-668f-4ced-9954-60259cc5d939

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_66.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PTopPowerDiagonal
import Theorems.hex_89.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sum_pow_card_of_sq_eq_zero_47b8eab5813d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace TopPowerDiagonal
theorem _root_.solution : TopPowerDiagonal.Statement := by
  intro S _ D ω lam hω
  have h := (sum_pow_card_of_sq_eq_zero (fun j => lam j * ω j)
    (fun j => by rw [mul_pow, hω j, mul_zero]) (univ : Finset (Fin D))).2
  rw [card_univ, Fintype.card_fin, prod_mul_distrib] at h
  rw [h, mul_assoc]
end TopPowerDiagonal
end GroundTheory.Heights₂.Heights.FlagBundles
