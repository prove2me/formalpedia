-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_svm_hinge_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:14:55.221517+00:00
-- url     : https://prove2.me/submissions/acdee2d2-225b-4579-9b3c-4072cb449bab

import Theorems.hex_9a.hex_66.Thm_FoundationsML_MultiClass_margin_bound_kernel_multiclass_v2

open MeasureTheory FoundationsML.MultiClass

lemma mlf_one_le_hinge (u : ℝ) : MarginLossFunction 1 u ≤ max (1 - u) 0 := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_left (by rw [div_one])
  · exact le_max_right _ _

theorem solution
    {X Hb : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (K : X → X → ℝ) (Φ : X → Hb) (hK : IsPDS K)
    (hΦ : ∀ x y, K x y = (inner (𝕜 := ℝ) (Φ x) (Φ y) : ℝ))
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (r : ℝ) (hr : 0 < r) (hrK : ∀ x, K x x ≤ r ^ 2)
    (k : ℕ) (hk2 : 2 ≤ k) (Λ : ℝ) (hΛ : 0 < Λ)
    (f : X → Fin k) (hf : Measurable f) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ KernelHypothesisClass Φ k 2 Λ, GeneralizationError D f h ≤
        (1 / (m : ℝ)) * ∑ i, max (1 - MarginFunction h (S i) (f (S i))) 0 +
          4 * (k : ℝ) * Real.sqrt (r ^ 2 * Λ ^ 2 / m) +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  have h := margin_bound_kernel_multiclass_v2 D K Φ hK hΦ hΦmeas r hr hrK k hk2 2 Λ
    (by norm_num) hΛ f hf m hm 1 one_pos δ hδ hδ1
  refine h.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS g hg
  have h1 := hS g hg
  have h2 : EmpiricalMarginLoss 1 S f g ≤
      (1 / (m : ℝ)) * ∑ i, max (1 - MarginFunction g (S i) (f (S i))) 0 := by
    unfold EmpiricalMarginLoss
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mlf_one_le_hinge _)
      (by positivity)
  simp only [one_pow, div_one] at h1
  linarith
