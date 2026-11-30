-- Prove2me | solution 1 for Kyprianou.Ch05.potentialSigmaFiniteOfFiniteLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:05:44.890982+00:00
-- url     : https://prove2.me/submissions/2d3b5c47-662f-44d5-bdbb-757fe5569d01

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Every lower half-line has finite mass by comparison with its positive exponential lower bound; countably many such half-lines cover the real line. -/
theorem solution
    (U : Measure ℝ)
    (h : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U) < ⊤) :
    SigmaFinite U := by
  classical
  let S : ℕ → Set ℝ := fun n => Iic (n : ℝ)
  apply Measure.sigmaFinite_of_countable (S := Set.range S) (Set.countable_range S)
  · rintro B ⟨n,rfl⟩
    let c : ENNReal := ENNReal.ofReal (Real.exp (-(n : ℝ)))
    have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    have hb : c * U (S n) ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U := by
      calc
        _ = ∫⁻ z, (S n).indicator (fun _ => c) z ∂U := by
          rw [lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ S n
          · rw [Set.indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hz))
          · simp [Set.indicator_of_notMem hz]
    by_contra! hfin
    have htop : U (S n) = ⊤ := top_unique hfin
    rw [htop, ENNReal.mul_top hc] at hb
    exact (not_le_of_gt h) hb
  · ext z
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt z
    exact ⟨S n, ⟨n,rfl⟩, hn.le⟩

