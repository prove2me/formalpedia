-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonCappedUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:06:27.645939+00:00
-- url     : https://prove2.me/submissions/052a8f70-f7e0-4e3f-a4af-6d0c6f44c4b6

import Theorems.hex_26.hex_41.Thm_Kyprianou_Ch06_WorkerA_bertCompoundPoissonIIDMixture
import Theorems.hex_66.hex_d2.Thm_Kyprianou_Ch06_WorkerA_bertPoissonDistinguishedMarkCountShift
import Theorems.hex_23.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertPoissonGeometricNonnegativeSeries
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

/-- Capping a nonnegative sum is subadditive, so its capped moment is bounded by the intensity capped moment. -/
theorem solution (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (r : NNReal) (a : Real) (ha : 0 < a) :
    ENNReal.ofReal a * (KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)) (Ici a) ≤
      (r : ENNReal) * ∫⁻ u, ENNReal.ofReal (min a u) ∂F := by
  let g (u : Real) := ENNReal.ofReal (min a u)
  let C := KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)
  let M (n : Nat) := Measure.pi (fun _ : Fin n => F)
  let S (n : Nat) (z : Fin n → Real) := ∑ i, z i
  let A (n : Nat) := ∫⁻ z, g (S n z) ∂M n
  let b := ∫⁻ u, g u ∂F
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hA (n : Nat) : A n ≤ (n : ENNReal) * b := by
    have hp : ∀ᵐ z ∂M n, ∀ i : Fin n, 0 ≤ z i := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_eval (fun _ : Fin n => F) i).quasiMeasurePreserving.ae hF
    calc
      A n ≤ ∫⁻ z, ∑ i : Fin n, g (z i) ∂M n := by
        apply lintegral_mono_ae
        filter_upwards [hp] with z hz
        by_cases h : ∃ i, a ≤ z i
        · obtain ⟨i,hi⟩ := h
          calc
            g (S n z) ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ = g (z i) := by change ENNReal.ofReal a = ENNReal.ofReal (min a (z i)); rw [min_eq_left hi]
            _ ≤ _ := Finset.single_le_sum (f := fun j => g (z j)) (fun _ _ => bot_le) (Finset.mem_univ i)
        · push_neg at h
          have he : ∑ i, g (z i) = ENNReal.ofReal (S n z) := by
            simp only [g,min_eq_right (le_of_lt (h _))]
            rw [ENNReal.ofReal_sum_of_nonneg]
            exact fun i _ => hz i
          rw [he]
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = _ := by
        rw [lintegral_finsetSum (μ := M n) Finset.univ (f := fun i z => g (z i)) (fun i _ => hg.comp (measurable_pi_apply i))]
        have ht (i : Fin n) : (∫⁻ z, g (z i) ∂M n) = b :=
          (measurePreserving_eval (fun _ : Fin n => F) i).lintegral_comp hg
        simp_rw [ht]
        simp [nsmul_eq_mul]
  have hzero : A 0 = 0 := by simp [A,S,g,min_eq_right ha.le]
  have hshift := Kyprianou.Ch06.WorkerA.bertPoissonDistinguishedMarkCountShift r A
    (fun _ => b) hzero (fun n => hA (n+1))
  have hsum : (∑' n : Nat, poissonMeasure r {n}) = 1 := by
    simpa using Kyprianou.Ch06.WorkerA.bertPoissonGeometricNonnegativeSeries r 1 (by norm_num)
  have hmoment : (∫⁻ u, g u ∂C) ≤ (r : ENNReal) * b := by
    rw [show C = _ from Kyprianou.Ch06.WorkerA.bertCompoundPoissonIIDMixture F r,
      lintegral_sum_measure]
    simp_rw [lintegral_smul_measure,smul_eq_mul]
    have hm (n : Nat) : Measurable (fun z : Fin n → Real => ∑ i, z i) := by fun_prop
    simp_rw [lintegral_map hg (hm _)]
    change (∑' n : Nat, poissonMeasure r {n} * A n) ≤ _
    rw [ENNReal.tsum_mul_right,hsum,one_mul] at hshift
    exact hshift
  calc
    _ = ∫⁻ u, (Ici a).indicator (fun _ => ENNReal.ofReal a) u ∂C := by
      rw [lintegral_indicator_const measurableSet_Ici]
    _ ≤ ∫⁻ u, g u ∂C := by
      apply lintegral_mono
      intro u
      by_cases hu : a ≤ u
      · rw [indicator_of_mem (show u ∈ Ici a from hu)]
        change ENNReal.ofReal a ≤ ENNReal.ofReal (min a u)
        rw [min_eq_left hu]
      · simp [indicator_of_notMem (show u ∉ Ici a from hu)]
    _ ≤ _ := hmoment
