-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.causalTrace_take
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:44:29.598234+00:00
-- url     : https://prove2.me/submissions/3e44c373-2bcd-4938-9e6e-b05fd141ef0d

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    (causalTrace method x0 oracle n ω).take m =
      causalTrace method x0 oracle m ω := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst m
      rfl
  | succ n ih =>
      by_cases hmn' : m ≤ n
      · rw [causalTrace_succ, List.take_append_of_le_length]
        · exact ih hmn'
        · simpa using hmn'
      · have hm : m = n + 1 := by omega
        subst m
        simp [causalTrace_succ]
end V7.Stage7StrictRandomizedExpected
