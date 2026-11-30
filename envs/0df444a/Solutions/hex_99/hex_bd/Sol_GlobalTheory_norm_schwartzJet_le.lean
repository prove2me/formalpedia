-- Prove2me | solution 1 for GlobalTheory.norm_schwartzJet_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:52.277923+00:00
-- url     : https://prove2.me/submissions/70f47efc-37fa-4e55-a598-2e1a8ccc3076

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory
theorem _root_.solution (K N : ℕ) (f : SchwartzMap V ℂ) :
    ‖schwartzJet K N f‖ ≤ 2 ^ K * (Finset.Iic (K, N)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun n => ?_
  exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => schwartzJet_norm_bound K N f n x
end GlobalTheory
