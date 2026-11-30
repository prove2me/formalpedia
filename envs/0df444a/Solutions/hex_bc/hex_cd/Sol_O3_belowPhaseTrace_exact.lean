-- Prove2me | solution 1 for O3.belowPhaseTrace_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:58.122748+00:00
-- url     : https://prove2.me/submissions/6dd40e10-118f-4a39-86ff-703cc28ad126

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.belowWeight_zero
attribute [local simp] O3.belowWeight_one

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) :
    ObservationTraceExact oracle (belowPhaseTrace oracle y accelerated) := by
  intro observation hobservation
  rw [belowPhaseTrace, List.mem_flatMap] at hobservation
  obtain ⟨i, _, hi⟩ := hobservation
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl
end O3
