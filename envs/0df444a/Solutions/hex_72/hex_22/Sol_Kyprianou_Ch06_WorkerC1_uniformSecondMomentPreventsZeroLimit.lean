-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.uniformSecondMomentPreventsZeroLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:45:25.425206+00:00
-- url     : https://prove2.me/submissions/31fb01ca-1934-422f-833e-f880ee262e59

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (a : Real) (ha : 0 < a)
    (hZ : ∀ n, Integrable (Z n) P ∧ Integrable (fun w => (Z n w)^2) P)
    (hn : ∀ n w, 0 ≤ Z n w)
    (hm : ∀ n, a ≤ ∫ w, Z n w ∂P)
    (hsq : ∀ n, (∫ w, (Z n w)^2 ∂P) ≤ 2) :
    ¬ (∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (nhds 0)) := by
  intro hlim
  let K : Real := 4/a
  have hK : 0 < K := by dsimp [K]; positivity
  let f (n : Nat) (w : Omega) := min (Z n w) K
  have hfn (n : Nat) (w : Omega) : 0 ≤ f n w := le_min (hn n w) hK.le
  have hfb (n : Nat) (w : Omega) : f n w ≤ K := min_le_right _ _
  have hfm (n : Nat) : AEStronglyMeasurable (f n) P :=
    ((hZ n).1.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have hfi (n : Nat) : Integrable (f n) P := (integrable_const K).mono' (hfm n)
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hfn n w)]; exact hfb n w)
  have hfl : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (nhds 0) := by
    filter_upwards [hlim] with w hw
    simpa [f,min_eq_left hK.le] using hw.min (tendsto_const_nhds (x := K))
  have hI := tendsto_integral_of_dominated_convergence (fun _ : Omega => K)
    hfm (integrable_const K)
    (fun n => Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hfn n w)]; exact hfb n w)
    hfl
  have hI' : Tendsto (fun n => ∫ w, f n w ∂P) atTop (nhds 0) := by simpa using hI
  have hbound (n : Nat) : a ≤ (∫ w, f n w ∂P) + 2/K := by
    have hp (w : Omega) : Z n w ≤ f n w + (Z n w)^2/K := by
      by_cases h : Z n w ≤ K
      · simp only [f,min_eq_left h]
        exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hK.le)
      · have h' : K ≤ Z n w := le_of_not_ge h
        have hh : Z n w * K ≤ (Z n w)^2 := by nlinarith [mul_nonneg (hn n w) (sub_nonneg.mpr h')]
        have hz := (le_div_iff₀ hK).mpr hh
        simp only [f,min_eq_right h']
        linarith
    have hInt := integral_mono (hZ n).1 ((hfi n).add ((hZ n).2.div_const K)) hp
    change (∫ w, Z n w ∂P) ≤ ∫ w, f n w + (Z n w)^2/K ∂P at hInt
    rw [integral_add (hfi n) ((hZ n).2.div_const K),integral_div] at hInt
    exact (hm n).trans (hInt.trans (add_le_add_right
      ((div_le_div_iff_of_pos_right hK).mpr (hsq n)) _))
  have hlim' : Tendsto (fun n => (∫ w, f n w ∂P) + 2/K) atTop (nhds (2/K)) := by
    simpa using hI'.add (tendsto_const_nhds (x := 2/K))
  have hle := ge_of_tendsto hlim' (Eventually.of_forall hbound)
  have hEq : 2/K = a/2 := by dsimp [K]; field_simp <;> norm_num
  linarith
