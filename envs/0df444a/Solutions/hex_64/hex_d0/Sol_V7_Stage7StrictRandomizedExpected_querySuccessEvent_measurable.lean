-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.querySuccessEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:46.03963+00:00
-- url     : https://prove2.me/submissions/55f6e8ab-62b1-42c0-a312-286baadf13f0

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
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
import Theorems.hex_70.hex_9b.Thm_V7_Stage7StrictRandomizedExpected_causalQuery_measurable
import Theorems.hex_5a.hex_3f.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_measurable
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
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe)
    (hgrad : Measurable (fun x : StrictPoint => |oracle.gradient x 0|))
    (eps : ℝ) (heps : ∀ ω, (method ω).eps = eps) :
    ∀ n : ℕ, MeasurableSet {ω |
      ∃ obs ∈ causalTrace method x0 oracle n ω,
        |oracle.gradient obs.point 0| ≤ (method ω).eps} := by
  intro n
  induction n with
  | zero => simpa using (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))
  | succ n ih =>
      have htrace := causalTrace_measurable method x0 oracle hobserve n
      have hquery := causalQuery_measurable method x0 n htrace
      have hlast : MeasurableSet {ω |
          |oracle.gradient
            (causalQuery method x0 ω n (causalTrace method x0 oracle n ω)) 0| ≤
              (method ω).eps} := by
        have hm := hgrad.comp hquery
        have hs : MeasurableSet {ω |
            |oracle.gradient
              (causalQuery method x0 ω n (causalTrace method x0 oracle n ω)) 0| ≤ eps} :=
          hm measurableSet_Iic
        convert hs using 1
        ext ω
        simp [heps ω]
      have hu := ih.union hlast
      convert hu using 1
      ext ω
      simp [causalTrace_succ, O3.PairOracle.observe]
end V7.Stage7StrictRandomizedExpected
