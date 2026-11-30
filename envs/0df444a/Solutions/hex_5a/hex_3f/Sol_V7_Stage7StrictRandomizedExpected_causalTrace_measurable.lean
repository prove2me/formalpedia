-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.causalTrace_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:45.342919+00:00
-- url     : https://prove2.me/submissions/aca32d75-fe0f-4495-b19a-9ed23522392f

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Theorems.hex_a7.hex_20.Thm_V7_Stage7StrictRandomizedExpected_measurable_strictTranscript_of_fixedLength
import Theorems.hex_5c.hex_a6.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_get
import Theorems.hex_70.hex_9b.Thm_V7_Stage7StrictRandomizedExpected_causalQuery_measurable

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe) :
    ∀ n : ℕ, Measurable (causalTrace method x0 oracle n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      apply measurable_strictTranscript_of_fixedLength (n := n)
      · intro k hk
        have hquery : Measurable (fun ω => causalQuery method x0 ω k
            (causalTrace method x0 oracle k ω)) :=
          causalQuery_measurable method x0 k (ih k hk)
        have hobs := hobserve.comp hquery
        convert hobs using 1
        funext ω
        exact causalTrace_get method x0 oracle n k hk ω
      · exact fun seed => causalTrace_length method x0 oracle n seed
end V7.Stage7StrictRandomizedExpected
