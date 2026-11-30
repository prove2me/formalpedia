-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.finiteDisplacementBound_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:44.639379+00:00
-- url     : https://prove2.me/submissions/8f41deed-21b4-4a29-836b-15dba7eef8a5

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Theorems.hex_66.hex_20.Thm_V7_Stage7StrictRandomizedExpected_traceDisplacementBound_lt_iff

set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (N : ℕ) (ω : Ω) {H : ℝ} (hH : 0 < H) :
    finiteDisplacementBound method x0 oracle N ω < H ↔
      (∀ obs ∈ causalTrace method x0 oracle N ω,
        obs.point 0 - x0 0 < H) ∧
      (method ω).output N (causalTrace method x0 oracle N ω) 0 - x0 0 < H := by
  rw [finiteDisplacementBound, max_lt_iff,
    traceDisplacementBound_lt_iff x0 _ hH]
end V7.Stage7StrictRandomizedExpected
