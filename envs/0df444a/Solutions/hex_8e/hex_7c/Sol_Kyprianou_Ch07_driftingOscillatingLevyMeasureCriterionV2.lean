-- Prove2me | solution 1 for Kyprianou.Ch07.driftingOscillatingLevyMeasureCriterionV2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:47:19.196423+00:00
-- url     : https://prove2.me/submissions/4f06ee28-bdeb-47b5-b430-782ad04433e8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5f.hex_c5.Thm_Kyprianou_Ch07_Bridges_strictExtendedMeanDrift
import Theorems.hex_53.hex_9b.Thm_Kyprianou_Ch07_Bridges_finiteZeroMeanLevyOscillates
import Theorems.hex_e0.hex_6a.Thm_Kyprianou_Ch07_undefinedMeanEricksonLevyTrichotomyV2
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch07

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi) :
    (((positiveMeanPart P X < negativeMeanPart P X) ∨
       (HasUndefinedLevyMean P X ∧ negativeDriftTailTestV2 Pi < ⊤) →
       DriftsToNegInfinity P X) ∧
     ((negativeMeanPart P X < positiveMeanPart P X) ∨
       (HasUndefinedLevyMean P X ∧ positiveDriftTailTestV2 Pi < ⊤) →
       DriftsToPosInfinity P X) ∧
     (((positiveMeanPart P X = negativeMeanPart P X ∧
        positiveMeanPart P X < ⊤) ∨
       (HasUndefinedLevyMean P X ∧
        negativeDriftTailTestV2 Pi = ⊤ ∧
        positiveDriftTailTestV2 Pi = ⊤)) →
       IsNontrivialLevyProcess P X →
       OscillatesAtInfinity P X)) := by
  have hs := Kyprianou.Ch07.Bridges.strictExtendedMeanDrift P X hX
  refine ⟨?_,?_,?_⟩
  · rintro (h|⟨hu,ht⟩)
    · exact hs.2 h
    · exact (Kyprianou.Ch07.undefinedMeanEricksonLevyTrichotomyV2 P X b sigma2 Pi hX hTriplet hu).1 ht
  · rintro (h|⟨hu,ht⟩)
    · exact hs.1 h
    · exact (Kyprianou.Ch07.undefinedMeanEricksonLevyTrichotomyV2 P X b sigma2 Pi hX hTriplet hu).2.1 ht
  · rintro (⟨he,hf⟩|⟨hu,hn,hp⟩) hnontrivial
    · exact Kyprianou.Ch07.Bridges.finiteZeroMeanLevyOscillates P X hX he hf hnontrivial
    · exact (Kyprianou.Ch07.undefinedMeanEricksonLevyTrichotomyV2 P X b sigma2 Pi hX hTriplet hu).2.2 hn hp
