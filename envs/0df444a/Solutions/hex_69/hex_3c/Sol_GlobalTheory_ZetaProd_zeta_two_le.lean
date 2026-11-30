-- Prove2me | solution 1 for GlobalTheory.ZetaProd.zeta_two_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:29.618837+00:00
-- url     : https://prove2.me/submissions/6a4ac99c-0916-4b87-aeee-e0edafaea7cc

import Mathlib
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory
open GlobalTheory.ZetaProd
namespace GlobalTheory.ZetaProd
theorem _root_.solution : (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2) ≤ 1.645 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have h2 : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    simpa using h
  rw [h2.tsum_eq]
  have := Real.pi_lt_d4
  have := Real.pi_pos
  nlinarith
end GlobalTheory.ZetaProd
