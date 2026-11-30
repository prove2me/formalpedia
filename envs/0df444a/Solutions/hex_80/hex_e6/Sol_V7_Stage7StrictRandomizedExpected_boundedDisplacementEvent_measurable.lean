-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.boundedDisplacementEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:49.59385+00:00
-- url     : https://prove2.me/submissions/dc57d7e2-7281-4bba-8fc4-e2450c78d0d8

import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace
import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Theorems.hex_bf.hex_f8.Thm_V7_Stage7StrictRandomizedExpected_finiteDisplacementBound_measurable
import Theorems.hex_6d.hex_f4.Thm_V7_Stage7StrictRandomizedExpected_finiteDisplacementBound_lt_iff

set_option autoImplicit true
open MeasureTheory Filter
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (oracle : PairOracle 1) (hobserve : Measurable oracle.observe)
    (N : ℕ) {H : ℝ} (hH : 0 < H) :
    MeasurableSet {ω |
      (∀ obs ∈ causalTrace method x0 oracle N ω,
        obs.point 0 - x0 0 < H) ∧
      (method ω).output N (causalTrace method x0 oracle N ω) 0 - x0 0 < H} := by
  have hm := finiteDisplacementBound_measurable method x0 oracle hobserve N
  have hs : MeasurableSet {ω | finiteDisplacementBound method x0 oracle N ω < H} :=
    hm measurableSet_Iio
  convert hs using 1
  ext ω
  exact (finiteDisplacementBound_lt_iff method x0 oracle N ω hH).symm
end V7.Stage7StrictRandomizedExpected
