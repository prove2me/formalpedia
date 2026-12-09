-- Prove2me | solution 1 for Kyprianou.Ch02.levyItoMarkRegionPairIndependentV1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T05:24:29.9269+00:00
-- url     : https://prove2.me/submissions/dc2e3fc0-bd83-4c7f-a65a-1ea66a1cf00a

import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Theorems.hex_05.hex_98.Thm_Kyprianou_Ch02_levyItoTripleIndependentFromMarkRegionPathsV1

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open scoped Topology

open Kyprianou Kyprianou.Ch02

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ)
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    [SigmaFinite levyMeasure]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (a : ℝ) (σ : ℝ≥0)
    (B : LevyStochCalc.Brownian.BrownianMotion P)
    (hDrivers : ProbabilityTheory.IndepFun
      (fun ω => fun (t : ℝ) => B.W t ω)
      (fun ω => N.N ω) P)
    (L S : Ω → ℝ≥0 → ℝ)
    (hL : Measurable[(⨆ C ∈ {C : Set (ℝ × ℝ) |
        C ⊆ ((Set.univ : Set ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}) ∧ MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω C) inferInstance)] L)
    (hS : Measurable[(⨆ C ∈ {C : Set (ℝ × ℝ) |
        C ⊆ ((Set.univ : Set ℝ) ×ˢ {x : ℝ | |x| < 1}) ∧ MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω C) inferInstance)] S) :
    IndepFun
      (fun (ω : Ω) (t : ℝ≥0) => (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ))
      (fun ω => (L ω, S ω)) P ∧ IndepFun L S P := by
  -- Triple independence from the Proved parent.
  have hTrip := levyItoTripleIndependentFromMarkRegionPathsV1 P levyMeasure hlevyMeasure
    N a σ B hDrivers L S hL hS
  -- Unfold the definition to `iIndepFun` over `Fin 3`.
  have hInd : iIndepFun
      (fun (i : Fin 3) (ω : Ω) (t : ℝ≥0) =>
        if i = 0 then (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ) else
        if i = 1 then L ω t else S ω t) P := hTrip
  -- Each region σ-algebra sits below the ambient one, since every
  -- PRM evaluation `ω ↦ N ω C` is measurable.
  have hmeasL : Measurable L :=
    hL.mono (by
      apply iSup₂_le
      intro C hC
      exact (N.measurable_eval hC.2).comap_le) le_rfl
  have hmeasS : Measurable S :=
    hS.mono (by
      apply iSup₂_le
      intro C hC
      exact (N.measurable_eval hC.2).comap_le) le_rfl
  have hmeasG : Measurable (fun (ω : Ω) (t : ℝ≥0) =>
      (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ)) := by
    apply measurable_pi_lambda
    intro t
    exact ((B.measurable_eval (t : ℝ)).const_mul (σ : ℝ)).sub measurable_const
  have hmeas : ∀ i : Fin 3, Measurable (fun (ω : Ω) (t : ℝ≥0) =>
      if i = 0 then (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ) else
      if i = 1 then L ω t else S ω t) := by
    intro i
    fin_cases i
    · simpa using hmeasG
    · simpa using hmeasL
    · simpa using hmeasS
  -- Pair extraction: the Brownian leg is independent of the (large, small) pair.
  have h1 : IndepFun
      (fun (ω : Ω) (t : ℝ≥0) => (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ))
      (fun ω => (L ω, S ω)) P :=
    (hInd.indepFun_prodMk hmeas 1 2 0 (by decide) (by decide)).symm
  -- Pairwise extraction: the large-mark and small-mark legs are independent.
  have h2 : IndepFun L S P :=
    hInd.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  exact ⟨h1, h2⟩
