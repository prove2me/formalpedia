-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.hardSuccessEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:49.105619+00:00
-- url     : https://prove2.me/submissions/4c93b8c4-7034-45b9-ae91-9fdb0fa292fa

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Theorems.hex_cf.hex_00.Thm_V7_Stage7StrictRandomizedExpected_hardGradientMagnitude_measurable
import Theorems.hex_64.hex_d0.Thm_V7_Stage7StrictRandomizedExpected_querySuccessEvent_measurable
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
import Theorems.hex_fd.hex_38.Thm_V7_Stage7StrictRandomizedExpected_causalOutput_measurable
import Theorems.hex_5a.hex_3f.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_measurable
import Theorems.hex_e1.hex_10.Thm_V7_Stage7StrictRandomizedExpected_hardObserve_measurable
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
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (eps H : ℝ) (heps : ∀ ω, (method ω).eps = eps) (N : ℕ) :
    MeasurableSet {ω | StrictSuccessThrough (method ω) (hardOracle eps x0 H)
      (causalTrace method x0 (hardOracle eps x0 H) N ω) N} := by
  let oracle := hardOracle eps x0 H
  have hobserve : Measurable oracle.observe := hardObserve_measurable eps x0 H
  have hgrad : Measurable (fun x : StrictPoint => |oracle.gradient x 0|) :=
    hardGradientMagnitude_measurable eps x0 H
  have hquery := querySuccessEvent_measurable method x0 oracle hobserve hgrad eps heps N
  have htrace := causalTrace_measurable method x0 oracle hobserve N
  have hout := causalOutput_measurable method N htrace
  have houtput : MeasurableSet {ω |
      |oracle.gradient ((method ω).output N (causalTrace method x0 oracle N ω)) 0| ≤
        (method ω).eps} := by
    have hm := hgrad.comp hout
    have hs : MeasurableSet {ω |
        |oracle.gradient ((method ω).output N (causalTrace method x0 oracle N ω)) 0| ≤ eps} :=
      hm measurableSet_Iic
    convert hs using 1
    ext ω
    simp [heps ω]
  have hu := hquery.union houtput
  convert hu using 1
  ext ω
  simp only [StrictSuccessThrough, Set.mem_setOf_eq, Set.mem_union]
  rw [show (causalTrace method x0 oracle N ω).take N =
      causalTrace method x0 oracle N ω by
        rw [List.take_eq_self_iff]
        simp]
end V7.Stage7StrictRandomizedExpected
