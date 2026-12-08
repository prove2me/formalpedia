-- Prove2me | solution 2 for BookProof.ChapterMixedPrior.continuousPart_eq_zero_of_isPurelyAtomic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:30.075682+00:00
-- url     : https://prove2.me/submissions/9b97483e-e502-4fd2-93e2-28a5ddf3fcf0

-- Generated from ChapterMixedPrior.lean — theorem BookProof.ChapterMixedPrior.continuousPart_eq_zero_of_isPurelyAtomic
import Mathlib
import Definitions.hex_73.hex_ad.Def_ChapterMixedPrior
import Definitions.hex_f2.hex_78.Def_ChapterAtomicDecomposition
open BookProof.ChapterAtomicDecomposition
open BookProof.ChapterMixedPrior


open MeasureTheory ProbabilityTheory


open BookProof.ChapterAtomicDecomposition

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
theorem solution {mu : Measure X} (h : IsPurelyAtomic mu) :
    continuousPart mu = 0 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold continuousPart; first | fun_prop | continuity | measurability | simp_all | aesop)
