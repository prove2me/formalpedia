-- Prove2me | solution 1 for Kyprianou.Ch02.compensatedSmallJumpUniformLimitHasIndependentIncrementsV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-23T20:59:36.770808+00:00
-- url     : https://prove2.me/submissions/3a52c505-65ee-44e3-8bdb-55160e866cff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e7.hex_80.Thm_Kyprianou_Ch02_compensatedBandIndependentIncrementsV1
import Theorems.hex_cf.hex_af.Thm_Kyprianou_Ch02_compensatedUniformLimitIndependenceFromBandsV1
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

open Kyprianou Kyprianou.Ch02
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (M : ℝ≥0 → Ω → ℝ)
    (hzero : M 0 = fun _ => 0)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ)) :
    ProbabilityTheory.HasIndependentIncrements M P
    := by
  have hbands : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ProbabilityTheory.HasIndependentIncrements
        (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε) P :=
    fun ε hε hε1 =>
      Kyprianou.Ch02.compensatedBandIndependentIncrementsV1
        P levyMeasure hlevyMeasure N ε hε hε1
  exact Kyprianou.Ch02.compensatedUniformLimitIndependenceFromBandsV1
    P levyMeasure hlevyMeasure N M hzero huniform hbands

