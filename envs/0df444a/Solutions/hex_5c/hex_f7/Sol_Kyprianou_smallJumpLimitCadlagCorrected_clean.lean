-- Prove2me | solution 1 for Kyprianou.smallJumpLimitCadlagCorrected_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:34:06.264222+00:00
-- url     : https://prove2.me/submissions/e116e8b9-a7f3-488a-b993-b0f1e3d31d19

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.smallJumpLimitCadlagCorrected
-- Original proof   : submission 0de83211-d4a6-4571-b512-bc047caf2212 by WillR (2026-11-23T19:36:06.210563+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_62.hex_27.Thm_Kyprianou_Ch02_smallJumpLimitStochasticUniformCoreV1_clean
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure) :
    ∃ (M : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      ProbabilityTheory.IsLevyProcess M P ∧
      Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ ∧
      MeasureTheory.Martingale M ℱ P ∧
      (∀ t, MemLp (M t) 2 P) ∧
      (∀ᵐ ω ∂P,
        (∀ t : ℝ≥0,
          ContinuousWithinAt (fun s => M s ω) (Set.Ici t) t) ∧
        ∀ t : ℝ≥0, 0 < t →
          ∃ l : ℝ,
            Tendsto (fun s => M s ω)
              (nhdsWithin t (Set.Iio t)) (nhds l)) ∧
      (∀ᵐ ω ∂P,
        Set.Countable {t : ℝ≥0 |
          ¬ ContinuousAt (fun s => M s ω) t}) ∧
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ)
      := by
  rcases Kyprianou.Ch02.smallJumpLimitStochasticUniformCoreV1_clean
      P levyMeasure hlevyMeasure N with
    ⟨M, ℱ, hlevy, hfil, hmart, hlp, huniform⟩
  have hpaths : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0,
        ContinuousWithinAt (fun s => M s ω) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t →
        ∃ l : ℝ, Tendsto (fun s => M s ω)
          (nhdsWithin t (Set.Iio t)) (nhds l) := by
    filter_upwards [hlevy.cadlag_ae] with ω hcad
    constructor
    · intro t
      exact (hcad t).1
    · intro t _
      exact (hcad t).2
  have hcount : ∀ᵐ ω ∂P,
      Set.Countable {t : ℝ≥0 | ¬ ContinuousAt (fun s => M s ω) t} := by
    filter_upwards [hpaths] with ω hω
    exact Kyprianou.Ch02.cadlagNNRealDiscontinuitiesCountableV1
      (fun s => M s ω) hω.1 hω.2
  exact ⟨M, ℱ, hlevy, hfil, hmart, hlp, hpaths, hcount, huniform⟩
