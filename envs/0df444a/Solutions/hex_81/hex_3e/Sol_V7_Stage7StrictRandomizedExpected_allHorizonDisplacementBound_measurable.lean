-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.allHorizonDisplacementBound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:54.111288+00:00
-- url     : https://prove2.me/submissions/d0822d46-3141-41da-a31a-9e3506e28d79

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Theorems.hex_fd.hex_38.Thm_V7_Stage7StrictRandomizedExpected_causalOutput_measurable
import Theorems.hex_70.hex_9b.Thm_V7_Stage7StrictRandomizedExpected_causalQuery_measurable
import Theorems.hex_5a.hex_3f.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_measurable
import Theorems.hex_fc.hex_e3.Thm_V7_Stage7StrictRandomizedExpected_strictAffineObserve_measurable


set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint) (eps : ℝ) :
    ∀ N, Measurable (allHorizonDisplacementBound method x0 eps N) := by
  intro N
  induction N with
  | zero =>
      have htrace := causalTrace_measurable method x0 (strictAffineOracle eps x0)
        (strictAffineObserve_measurable eps x0) 0
      have hout := causalOutput_measurable method 0 htrace
      exact measurable_const.max ((measurable_pi_apply 0 |>.comp hout).sub measurable_const)
  | succ n ih =>
      have htraceN := causalTrace_measurable method x0 (strictAffineOracle eps x0)
        (strictAffineObserve_measurable eps x0) n
      have hquery := causalQuery_measurable method x0 n htraceN
      have htraceSucc := causalTrace_measurable method x0 (strictAffineOracle eps x0)
        (strictAffineObserve_measurable eps x0) (n + 1)
      have hout := causalOutput_measurable method (n + 1) htraceSucc
      exact ih.max (((measurable_pi_apply 0 |>.comp hquery).sub measurable_const).max
        ((measurable_pi_apply 0 |>.comp hout).sub measurable_const))
end V7.Stage7StrictRandomizedExpected
