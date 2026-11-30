-- Prove2me | solution 1 for FoundationsML.MultiClass.predicate_class_relative_reach_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:32:38.707771+00:00
-- url     : https://prove2.me/submissions/6062bd66-ee06-4b7f-9c22-a44fe097f795

import Mathlib
import Theorems.hex_04.hex_6d.Thm_FoundationsML_MultiClass_relative_chernoff_empirical_upper_bound

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω 𝒵 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵)
    (hD : ∀ i, P.map (Z i) = D)
    (pred : 𝒜 → Set 𝒵) (hpred : ∀ A, MeasurableSet (pred A)) (len : 𝒜 → ℕ)
    (hks : Summable (fun A => (2 : ℝ) ^ (-(len A : ℝ))))
    (hk : ∑' A, (2 : ℝ) ^ (-(len A : ℝ)) ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -- `k_A = |S_A| = ∑ᵢ 1[Zᵢ ∈ A]` is the number of sample points satisfying `A`, `p̂_A = k_A / m`
    P {ω | ∃ A, 0 < (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) ∧
        ((∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)) *
          (Real.sqrt (2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) +
            2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
          D.real (pred A) - (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)} ≤
      ENNReal.ofReal δ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- per-predicate bound
  have hA : ∀ A, P {ω | 0 < (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) ∧
        ((∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)) *
          (Real.sqrt (2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) +
            2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
          D.real (pred A) - (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)} ≤
      ENNReal.ofReal (δ * (2 : ℝ) ^ (-(len A : ℝ))) := by
    intro A
    set S := pred A
    set f : 𝒵 → ℝ := S.indicator (fun _ => (1 : ℝ)) with hf
    have hfm : Measurable f := measurable_const.indicator (hpred A)
    set X : Fin m → Ω → ℝ := fun i ω => f (Z i ω) with hX
    have hXm : ∀ i, Measurable (X i) := fun i => hfm.comp (hZ i)
    have hXind : iIndepFun X P := hind.comp (fun _ => f) (fun _ => hfm)
    have hX01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro i ω; simp only [hX, hf, Set.mem_Icc]
      by_cases h : Z i ω ∈ S <;> simp [Set.indicator, h]
    have hXp : ∀ i, ∫ ω, X i ω ∂P = D.real S := by
      intro i
      have : ∫ ω, f (Z i ω) ∂P = ∫ z, f z ∂(P.map (Z i)) :=
        (integral_map (hZ i).aemeasurable hfm.aestronglyMeasurable).symm
      simp only [hX]; rw [this, hD i, hf]; exact integral_indicator_one (hpred A)
    set δA := δ * (2 : ℝ) ^ (-(len A : ℝ)) with hδA
    have h2pos : 0 < (2 : ℝ) ^ (-(len A : ℝ)) := by positivity
    have h2le : (2 : ℝ) ^ (-(len A : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
    have hδA0 : 0 < δA := mul_pos hδ0 h2pos
    have hδA1 : δA ≤ 1 := by nlinarith
    have hT := FoundationsML.MultiClass.relative_chernoff_empirical_upper_bound P m hm X hXm hXind
      hX01 (D.real S) hXp δA hδA0 hδA1
    have hLA : Real.log (1 / δA) = len A * Real.log 2 + Real.log (1 / δ) := by
      rw [hδA, one_div, Real.log_inv, Real.log_mul hδ0.ne' h2pos.ne', Real.log_rpow (by norm_num),
        one_div, Real.log_inv]
      ring
    -- the count equals the sum of indicators
    have hcount : ∀ ω, (∑ i, S.indicator (fun _ => (1 : ℝ)) (Z i ω)) = ∑ i, X i ω := fun ω => rfl
    have hsub : {ω | 0 < (∑ i, S.indicator (fun _ => (1 : ℝ)) (Z i ω)) ∧
        ((∑ i, S.indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)) *
          (Real.sqrt (2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, S.indicator (fun _ => (1 : ℝ)) (Z i ω))) +
            2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, S.indicator (fun _ => (1 : ℝ)) (Z i ω))) <
          D.real S - (∑ i, S.indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)} ⊆
        {ω | (1 / (m : ℝ)) * ∑ i, X i ω +
          Real.sqrt (2 * ((1 / (m : ℝ)) * ∑ i, X i ω) * Real.log (1 / δA) / m) +
          2 * Real.log (1 / δA) / m < D.real S} := by
      intro ω ⟨hk0, hω⟩
      simp only [Set.mem_setOf_eq]
      rw [hLA, ← hcount]
      set k := (∑ i, S.indicator (fun _ => (1 : ℝ)) (Z i ω))
      set L := len A * Real.log 2 + Real.log (1 / δ)
      have hL : 0 ≤ L := by
        have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
        positivity
      have e1 : k / m * Real.sqrt (2 * L / k) = Real.sqrt (2 * (1 / m * k) * L / m) := by
        have e : 2 * (1 / m * k) * L / m = (k / m) ^ 2 * (2 * L / k) := by field_simp
        rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have e2 : k / m * (2 * L / k) = 2 * L / m := by field_simp
      rw [mul_add, e1, e2] at hω
      have e3 : 1 / (m : ℝ) * k = k / m := by ring
      rw [e3]; rw [e3] at hω
      linarith
    calc _ ≤ P {ω | (1 / (m : ℝ)) * ∑ i, X i ω +
          Real.sqrt (2 * ((1 / (m : ℝ)) * ∑ i, X i ω) * Real.log (1 / δA) / m) +
          2 * Real.log (1 / δA) / m < D.real S} := measure_mono hsub
      _ = ENNReal.ofReal (P.real _) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal δA := ENNReal.ofReal_le_ofReal hT
  rw [show {ω | ∃ A, 0 < (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) ∧
        ((∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)) *
          (Real.sqrt (2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) +
            2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
          D.real (pred A) - (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)} =
      ⋃ A, {ω | 0 < (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) ∧
        ((∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)) *
          (Real.sqrt (2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) +
            2 * (len A * Real.log 2 + Real.log (1 / δ)) /
              (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω))) <
          D.real (pred A) - (∑ i, (pred A).indicator (fun _ => (1 : ℝ)) (Z i ω)) / (m : ℝ)} by ext; simp]
  have hnn : ∀ A, 0 ≤ δ * (2 : ℝ) ^ (-(len A : ℝ)) := fun A => by positivity
  calc _ ≤ _ := measure_iUnion_le _
    _ ≤ ∑' A, ENNReal.ofReal (δ * (2 : ℝ) ^ (-(len A : ℝ))) := ENNReal.tsum_le_tsum hA
    _ = ENNReal.ofReal (∑' A, δ * (2 : ℝ) ^ (-(len A : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn (hks.mul_left δ)).symm
    _ ≤ ENNReal.ofReal δ := by
      apply ENNReal.ofReal_le_ofReal
      rw [tsum_mul_left]
      nlinarith
