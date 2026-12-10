-- Prove2me | solution 1 for Kyprianou.Ch02.compensatedSmallJumpUniformLimitHasIndependentIncrementsOfMartingaleV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:38:36.988153+00:00
-- url     : https://prove2.me/submissions/b1233389-6fad-4091-9871-19ff0105b0e6

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_cf.hex_af.Thm_Kyprianou_Ch02_compensatedUniformLimitIndependenceFromBandsV1
import Theorems.hex_e7.hex_80.Thm_Kyprianou_Ch02_compensatedBandIndependentIncrementsV1
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-- The uniform limit of the compensated small-jump bands has independent increments.

An a.s. uniform limit on compact time windows of processes with independent increments has
independent increments; that is the content of the proved card
`compensatedUniformLimitIndependenceFromBandsV1`.  The compensated band process
`compensatedSmallJumpBand P levyMeasure N ε` has independent increments for every scale `ε` in
`(0, 1)` by the proved card `compensatedBandIndependentIncrementsV1`: the compensated Poisson
integral over the band `[ε, 1)` is a sum of independent compound-Poisson increments over
disjoint intervals, the compensation being a deterministic linear drift.  Instantiating the
general transfer principle with that band hypothesis yields the conclusion.

The martingale hypothesis `hmart`, the completed-filtration hypothesis `hℱ` and the `MemLp`
hypothesis `hL2` are not needed: the conclusion follows already from the uniform-limit
hypothesis together with the independent increments of the bands. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (M : ℝ≥0 → Ω → ℝ)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hzero : M 0 = fun _ => 0)
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (hmart : MeasureTheory.Martingale M ℱ P)
    (hL2 : ∀ t, MemLp (M t) 2 P)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |Kyprianou.compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ))
    :
    ProbabilityTheory.HasIndependentIncrements M P := by
  refine Kyprianou.Ch02.compensatedUniformLimitIndependenceFromBandsV1 P levyMeasure hlevyMeasure N M
    hzero huniform ?_
  intro ε hε hε1
  exact Kyprianou.Ch02.compensatedBandIndependentIncrementsV1 P levyMeasure hlevyMeasure N ε hε hε1
