-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.causalTrace_get
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:44:30.16733+00:00
-- url     : https://prove2.me/submissions/54976190-632e-4381-829c-7273dd4dd018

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
    (oracle : PairOracle 1) (n t : ℕ) (ht : t < n) (ω : Ω) :
    (causalTrace method x0 oracle n ω).get
        ⟨t, by simpa using ht⟩ =
      oracle.observe (causalQuery method x0 ω t
        (causalTrace method x0 oracle t ω)) := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [causalTrace_succ]
      by_cases htn : t < n
      · change (causalTrace method x0 oracle n ω ++
            [oracle.observe (causalQuery method x0 ω n
              (causalTrace method x0 oracle n ω))])[t]'
                (by simp [causalTrace_length]; omega)
            = oracle.observe (causalQuery method x0 ω t
              (causalTrace method x0 oracle t ω))
        rw [List.getElem_append_left]
        exact ih htn
      · have hteq : t = n := by omega
        subst t
        change (causalTrace method x0 oracle n ω ++
            [oracle.observe (causalQuery method x0 ω n
              (causalTrace method x0 oracle n ω))])[n]'
                (by simp [causalTrace_length])
            = oracle.observe (causalQuery method x0 ω n
              (causalTrace method x0 oracle n ω))
        rw [List.getElem_append_right (by simp [causalTrace_length])]
        simp [causalTrace_length]
end V7.Stage7StrictRandomizedExpected
