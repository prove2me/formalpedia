-- Prove2me | solution 1 for Mata2024.Bridges.zeroPositiveCorePackage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:44:43.364226+00:00
-- url     : https://prove2.me/submissions/2c9f0e15-a3fd-40d5-b88a-92bf417ba732

import Theorems.hex_ba.hex_2c.Thm_Noba2021_Bridges_actualTripletTargetedAdapterWithChapterEight
import Theorems.hex_f7.hex_ce.Thm_Noba2021_Bridges_completedCoreWithUsualRiskWithChapterEight
import Theorems.hex_6e.hex_7e.Thm_Noba2021_Bridges_finitePositiveCoreIsUnboundedVariation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hV : ¬ Noba2021.BV M) (hzero : M.ν (Ioi 0)=0) :
    ∃ (FN : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (N : SpectrallyNegativeLevy P.completion FN),
      (∀ᵐ ω ∂P.completion,∀ t,N.X t ω=M.X t ω) ∧ ¬N.BoundedVariation ∧
        Noba2018.Periodic.RiskModel N := by
  obtain ⟨hν,hChar⟩ := Noba2021.Bridges.actualTripletTargetedAdapterWithChapterEight M
  let S : LevyKhintchineTriple := ⟨M.γ,M.σ2,M.ν,hν⟩
  have hRestr : M.ν=M.ν.restrict (Iio (0:ℝ)) := by
    have H : M.ν (Ici (0:ℝ))=0 := by
      rw [← show ({0}:Set ℝ) ∪ Ioi 0=Ici 0 by ext t; simp [le_iff_eq_or_lt,eq_comm],
        measure_union (by simp : Disjoint ({0}:Set ℝ) (Ioi 0)) measurableSet_Ioi,
        hν.1,hzero,zero_add]
    have hh : ∀ᵐ t ∂M.ν, t∈Iio (0:ℝ) := ae_iff.mpr (by
      change M.ν (Iio (0:ℝ))ᶜ=0
      rw [compl_Iio]
      exact H)
    exact (Measure.restrict_eq_self_of_ae_mem hh).symm
  obtain ⟨hNeg,hVar⟩ := Noba2021.Bridges.finitePositiveCoreIsUnboundedVariation M hV
    (by rw [hzero]; exact ENNReal.zero_lt_top) S hRestr rfl
  have hXm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  obtain ⟨FN,N,hN,_,_,_,hBV,hRisk,_⟩ :=
    Noba2021.Bridges.completedCoreWithUsualRiskWithChapterEight P M.X M.levy hXm S hNeg hVar hChar
  exact ⟨FN,N,hN,hBV,hRisk⟩
