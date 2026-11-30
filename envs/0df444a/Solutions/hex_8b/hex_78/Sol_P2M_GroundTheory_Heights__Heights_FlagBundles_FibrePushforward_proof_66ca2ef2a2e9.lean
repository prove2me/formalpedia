-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibrePushforward_proof_66ca2ef2a2e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:05.908732+00:00
-- url     : https://prove2.me/submissions/6ca674fb-1144-4e88-9aa9-219a847c3c1f

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_ac.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibrePushforward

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
open MeasureTheory
open scoped InnerProductSpace
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace FibrePushforward
theorem _root_.solution (h0 : SphereMoment.Statement) : FibrePushforward.Statement := by
  intro k hk a
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have h1 : m + 1 - 1 = m := by omega
  rw [h2, h1, (h0 a m).1, real_inner_self_eq_norm_sq, ← pow_mul]
  have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
end FibrePushforward
end GroundTheory.Heights₂.Heights.FlagBundles
