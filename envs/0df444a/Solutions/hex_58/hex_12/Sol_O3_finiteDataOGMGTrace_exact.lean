-- Prove2me | solution 1 for O3.finiteDataOGMGTrace_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:23.612839+00:00
-- url     : https://prove2.me/submissions/f78e6352-bd8c-44e1-8364-5ffc5d77beff

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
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


attribute [local simp] O3.euclideanPhaseTrace_length

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d n : ℕ} (oracle : PairOracle d)
    (newIterates : Fin n → Vec d) (terminalDescent : Vec d) :
    TraceExact oracle (finiteDataOGMGTrace oracle newIterates terminalDescent) := by
  intro observation hobservation
  rw [finiteDataOGMGTrace, List.mem_append] at hobservation
  rcases hobservation with hiter | hterminal
  · rw [List.mem_map] at hiter
    obtain ⟨i, _, rfl⟩ := hiter
    rfl
  · simp only [List.mem_singleton] at hterminal
    subst observation
    rfl
end O3
