-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_AlgStruct__expand_dcafc1848653
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:37.120388+00:00
-- url     : https://prove2.me/submissions/712c1a79-27ca-4f8a-b631-5a81e9368f19

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e8.hex_1b.Def_Development_EtaleCohomology_DivisorCycles_AlgStruct2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.AlgStruct₂
variable {C : Type} [Field C] {N n : ℕ} {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.AlgStruct₂
theorem _root_.solution (hp : Sys p) (Y : Mat C N) : Y = ∑ i, ∑ j, p i * Y * p j := by
  have h : Y = (∑ i, p i) * Y * (∑ j, p j) := by rw [hp.1.complete, one_mul, mul_one]
  conv_lhs => rw [h]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
end LateralTheory.DivDb.AlgStruct₂
