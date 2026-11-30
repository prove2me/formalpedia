-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.finiteDisplacementBound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:15.7468+00:00
-- url     : https://prove2.me/submissions/e1218fcd-3aca-4fad-bb2d-f3f220374065

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Theorems.hex_22.hex_42.Thm_V7_Stage7StrictRandomizedExpected_causalTraceDisplacementBound_measurable
import Theorems.hex_fd.hex_38.Thm_V7_Stage7StrictRandomizedExpected_causalOutput_measurable
import Theorems.hex_5a.hex_3f.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_measurable


set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe) (N : ℕ) :
    Measurable (finiteDisplacementBound method x0 oracle N) := by
  have htrace := causalTrace_measurable method x0 oracle hobserve N
  have hbound := causalTraceDisplacementBound_measurable method x0 oracle hobserve N
  have hout := causalOutput_measurable method N htrace
  exact hbound.max ((measurable_pi_apply 0 |>.comp hout).sub measurable_const)
end V7.Stage7StrictRandomizedExpected
