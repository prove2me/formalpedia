-- Prove2me | solution 1 for FoundationsML.MultiClass.encoding_length_srm_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:21:40.565844+00:00
-- url     : https://prove2.me/submissions/deab662c-c528-4baa-bd9b-6b67c165f448

import Mathlib

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω 𝒵 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒯]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵)
    (hD : ∀ i, P.map (Z i) = D)
    (err : 𝒯 → Set 𝒵) (herr : ∀ T, MeasurableSet (err T)) (len : 𝒯 → ℕ)
    (hks : Summable (fun T => (2 : ℝ) ^ (-(len T : ℝ))))
    (hk : ∑' T, (2 : ℝ) ^ (-(len T : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P {ω | ∃ T, (1 / (m : ℝ)) * ∑ i, (err T).indicator (fun _ => (1 : ℝ)) (Z i ω) +
        Real.sqrt ((Real.log 2 * len T + Real.log (1 / δ)) / (2 * m)) < D.real (err T)} ≤
      ENNReal.ofReal δ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  -- per-tree Hoeffding bound
  have hT : ∀ T, P {ω | (1 / (m : ℝ)) * ∑ i, (err T).indicator (fun _ => (1 : ℝ)) (Z i ω) +
      Real.sqrt ((Real.log 2 * len T + Real.log (1 / δ)) / (2 * m)) < D.real (err T)} ≤
      ENNReal.ofReal (δ * (2 : ℝ) ^ (-(len T : ℝ))) := by
    intro T
    set A := err T
    set f : 𝒵 → ℝ := A.indicator (fun _ => (1 : ℝ)) with hf
    have hfm : Measurable f := measurable_const.indicator (herr T)
    set η := Real.sqrt ((Real.log 2 * len T + Real.log (1 / δ)) / (2 * m)) with hη
    have hη0 : 0 ≤ η := Real.sqrt_nonneg _
    set W : Fin m → Ω → ℝ := fun i ω => -f (Z i ω) with hW
    have hWint : ∀ i, ∫ ω, W i ω ∂P = -D.real A := by
      intro i
      simp only [hW]
      rw [integral_neg]
      congr 1
      have : ∫ ω, f (Z i ω) ∂P = ∫ z, f z ∂(P.map (Z i)) :=
        (integral_map (hZ i).aemeasurable hfm.aestronglyMeasurable).symm
      rw [this, hD i, hf]; exact integral_indicator_one (herr T)
    set X : Fin m → Ω → ℝ := fun i ω => W i ω - ∫ ω', W i ω' ∂P with hX
    have hsub : ∀ i ∈ (univ : Finset (Fin m)), HasSubgaussianMGF (X i) ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2) P := by
      intro i _
      apply hasSubgaussianMGF_of_mem_Icc ((hfm.comp (hZ i)).neg.aemeasurable)
      refine ae_of_all _ fun ω => ?_
      simp only [hW, hf, Set.mem_Icc]
      by_cases h : Z i ω ∈ A <;> simp [Set.indicator, h]
    have hXind : iIndepFun X P := by
      have := hind.comp (fun i z => -f z - ∫ ω', W i ω' ∂P)
        (fun i => (hfm.neg).sub measurable_const)
      exact this
    have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXind hsub
      (ε := m * η) (by positivity)
    have hsumX : ∀ ω, ∑ i, X i ω = m * D.real A - ∑ i, f (Z i ω) := by
      intro ω
      simp only [hX]
      rw [sum_sub_distrib]
      simp_rw [hWint]
      simp only [hW, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsub_set : {ω | (1 / (m : ℝ)) * ∑ i, f (Z i ω) + η < D.real A} ⊆
        {ω | (m : ℝ) * η ≤ ∑ i, X i ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      rw [hsumX]
      have : ((1 / (m : ℝ)) * ∑ i, f (Z i ω)) * m = ∑ i, f (Z i ω) := by field_simp
      nlinarith
    have hc : ((∑ _i : Fin m, (‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) : ℝ) = m / 4 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      norm_num
      ring
    rw [hc] at hH
    have hexp : Real.exp (-((m : ℝ) * η) ^ 2 / (2 * (m / 4))) = δ * (2 : ℝ) ^ (-(len T : ℝ)) := by
      have hη2 : η ^ 2 = (Real.log 2 * len T + Real.log (1 / δ)) / (2 * m) :=
        Real.sq_sqrt (by positivity)
      have : -((m : ℝ) * η) ^ 2 / (2 * (m / 4)) = -(Real.log 2 * len T) + -Real.log (1 / δ) := by
        rw [mul_pow, hη2]; field_simp; ring
      rw [this, Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have e1 : Real.exp (-Real.log (1 / δ)) = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
      rw [e1, show Real.log 2 * -(len T : ℝ) = -(Real.log 2 * len T) by ring]
      ring
    rw [hexp] at hH
    calc P {ω | (1 / (m : ℝ)) * ∑ i, f (Z i ω) + η < D.real A}
        ≤ P {ω | (m : ℝ) * η ≤ ∑ i, X i ω} := measure_mono hsub_set
      _ = ENNReal.ofReal (P.real {ω | (m : ℝ) * η ≤ ∑ i, X i ω}) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (δ * (2 : ℝ) ^ (-(len T : ℝ))) := ENNReal.ofReal_le_ofReal hH
  -- union bound over the countable class
  have hU : {ω | ∃ T, (1 / (m : ℝ)) * ∑ i, (err T).indicator (fun _ => (1 : ℝ)) (Z i ω) +
      Real.sqrt ((Real.log 2 * len T + Real.log (1 / δ)) / (2 * m)) < D.real (err T)} =
      ⋃ T, {ω | (1 / (m : ℝ)) * ∑ i, (err T).indicator (fun _ => (1 : ℝ)) (Z i ω) +
        Real.sqrt ((Real.log 2 * len T + Real.log (1 / δ)) / (2 * m)) < D.real (err T)} := by
    ext ω; simp
  rw [hU]
  have hnn : ∀ T, 0 ≤ δ * (2 : ℝ) ^ (-(len T : ℝ)) := fun T => by positivity
  calc _ ≤ ∑' T, P {ω | (1 / (m : ℝ)) * ∑ i, (err T).indicator (fun _ => (1 : ℝ)) (Z i ω) +
        Real.sqrt ((Real.log 2 * len T + Real.log (1 / δ)) / (2 * m)) < D.real (err T)} :=
        measure_iUnion_le _
    _ ≤ ∑' T, ENNReal.ofReal (δ * (2 : ℝ) ^ (-(len T : ℝ))) := ENNReal.tsum_le_tsum hT
    _ = ENNReal.ofReal (∑' T, δ * (2 : ℝ) ^ (-(len T : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn (hks.mul_left δ)).symm
    _ ≤ ENNReal.ofReal δ := by
      apply ENNReal.ofReal_le_ofReal
      rw [tsum_mul_left]
      nlinarith
