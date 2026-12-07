-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.corrected_apply_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T05:01:18.648665+00:00
-- url     : https://prove2.me/submissions/fe9aee0a-80bb-43aa-8de3-529af22ac31a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ))) :
    ∃ (hσ : SigmaFinite (T.jumps.map ((↑) : ℝ≥0 → ℝ))),
      letI : SigmaFinite (T.jumps.map ((↑) : ℝ≥0 → ℝ)) := hσ
      ∃ (Ω : Type) (measΩ : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := measΩ
        ∃ (P : Measure Ω) (probP : IsProbabilityMeasure P),
          letI : IsProbabilityMeasure P := probP
          ∃ (B : LevyStochCalc.Brownian.BrownianMotion P)
      (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
      (Xgauss Xlarge Xsmall : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      (∀ t ω, Xgauss t ω = (↑(NNReal.sqrt T.gaussianVariance) : ℝ) * B.W (t : ℝ) ω - (-T.drift) * (t : ℝ)) ∧
      (∀ t ω, Xlarge t ω = Kyprianou.largeJumpProcess P (T.jumps.map ((↑) : ℝ≥0 → ℝ)) N t ω) ∧
      ProbabilityTheory.IsLevyProcess Xgauss P ∧
      ProbabilityTheory.IsLevyProcess Xlarge P ∧
      ProbabilityTheory.IsLevyProcess Xsmall P ∧
      Kyprianou.Ch02.IsCompletedPoissonFiltration P (T.jumps.map ((↑) : ℝ≥0 → ℝ)) N ℱ ∧
      MeasureTheory.Martingale Xsmall ℱ P ∧
      (∀ t, MemLp (Xsmall t) 2 P) ∧
      (∀ᵐ ω ∂P,
        (∀ t : ℝ≥0,
          ContinuousWithinAt (fun s => Xsmall s ω) (Set.Ici t) t) ∧
        Set.Countable
          {t : ℝ≥0 | ¬ ContinuousAt (fun s => Xsmall s ω) t} ∧
        ∀ t : ℝ≥0, 0 < t →
          ∃ l : ℝ,
            Tendsto (fun s => Xsmall s ω) (nhdsWithin t (Set.Iio t)) (nhds l) ∧
            (Xsmall t ω ≠ l → |Xsmall t ω - l| < 1)) ∧
      (∀ (t : ℝ≥0) (ξ : ℝ),
        charFun (P.map (Xsmall t)) ξ =
          Complex.exp ((((t : ℝ) : ℂ)) *
            ∫ x in Set.Ioo (-1 : ℝ) 1,
              ProbabilityTheory.levyCompensatedIntegrand ξ x ∂(T.jumps.map ((↑) : ℝ≥0 → ℝ)))) ∧
      Kyprianou.IndependentLevyItoComponents P Xgauss Xlarge Xsmall ∧
      ProbabilityTheory.IsLevyProcess
        (fun t ω => Xgauss t ω + Xlarge t ω + Xsmall t ω) P ∧
      ∀ (t : ℝ≥0) (ξ : ℝ),
        charFun
          (P.map (fun ω => Xgauss t ω + Xlarge t ω + Xsmall t ω)) ξ =
          Complex.exp ((((t : ℝ) : ℂ)) *
            Kyprianou.Ch01.levyTripleExponent
              ⟨T.drift, T.gaussianVariance, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ) := by
  obtain ⟨hσ, Ω, measΩ, P, probP, B, N, Xgauss, Xlarge, Xsmall, ℱ,
    hXg, hXl, hLg, hLl, hLs, hFilt, hMart, hLp, hReg, hCharSmall, hInd, hLevy, hChar⟩ :=
    Kyprianou.levyItoDecompositionCorrected (-T.drift) (NNReal.sqrt T.gaussianVariance)
      (T.jumps.map ((↑) : ℝ≥0 → ℝ)) hν
  exact ⟨hσ, Ω, measΩ, P, probP, B, N, Xgauss, Xlarge, Xsmall, ℱ,
    hXg, hXl, hLg, hLl, hLs, hFilt, hMart, hLp, hReg, hCharSmall, hInd, hLevy,
    by simpa only [neg_neg, NNReal.sq_sqrt] using hChar⟩
