-- Prove2me | solution 1 for Noba2021.Bridges.compoundPoissonProbabilityNonzeroBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:34.890664+00:00
-- url     : https://prove2.me/submissions/104fc618-a293-4057-944f-59faf54d6d4c

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsCompoundPoissonProcess P X) :
    ∃ B : ℝ≥0, ∀ t : ℝ≥0, P {ω | X t ω ≠ 0} ≤ (B:ℝ≥0∞)*(t:ℝ≥0∞) := by
  rcases hX with h | ⟨r,N,Y,hr,hN,hY,hpm,hpath,_,_,_,_,_⟩
  · refine ⟨0,fun t => ?_⟩
    have hh : P {ω | X t ω ≠ 0} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      exact h.mono (fun _ hw hp => hp (hw t))
    simp [hh]
  · refine ⟨r,fun t => ?_⟩
    have hb : ∀ᵐ ω ∂P, ω ∈ {ω | X t ω ≠ 0} → ω ∈ {ω | N t ω ≠ 0} := by
      filter_upwards [hpath] with ω ho
      intro hx hn
      have hh : N t ω = 0 := by simpa only [Set.mem_ofPred_eq, not_not] using hn
      exact hx (by rw [ho t,hh,Finset.range_zero,Finset.sum_empty])
    have hn : MeasurableSet {ω | N t ω = 0} := (hN t) (measurableSet_singleton _)
    have h' : (r:ℝ)*(t:ℝ) ≥ 0 := mul_nonneg r.coe_nonneg t.coe_nonneg
    calc
      _ ≤ P {ω | N t ω ≠ 0} := measure_mono_ae hb
      _ = 1 - ENNReal.ofReal (Real.exp (-((r:ℝ)*(t:ℝ)))) := by
        change P ({ω | N t ω = 0}ᶜ) = _
        rw [measure_compl hn (measure_ne_top P _),measure_univ,hpm t 0,poissonMeasure_singleton]
        simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,NNReal.coe_mul]
      _ ≤ _ := by
        have h1 : Real.exp (-((r:ℝ)*(t:ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr h')
        have h2 : (1:ℝ)-Real.exp (-((r:ℝ)*(t:ℝ))) ≤ (r:ℝ)*(t:ℝ) := by
          linarith [Real.add_one_le_exp (-((r:ℝ)*(t:ℝ)))]
        rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (Real.exp_pos _).le,
          ← ENNReal.coe_mul,← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa only [NNReal.coe_mul] using h2)
