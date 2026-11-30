-- Prove2me | solution 1 for FoundationsML.ModelSelection.nfold_cv_error_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:45.90463+00:00
-- url     : https://prove2.me/submissions/7f4f03e4-b1ee-4c05-ad97-55707bb289f1

import Mathlib

open MeasureTheory ProbabilityTheory

namespace FoundationsML.ModelSelection.NFCAux

lemma coord_integral {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    {m : ℕ} (f : X → ℝ) (hf : Measurable f) (i : Fin m) :
    ∫ S, f (S i) ∂(Measure.pi (fun _ : Fin m => D)) = ∫ x, f x ∂D := by
  have hmp := measurePreserving_eval (fun _ : Fin m => D) i
  have e := integral_map (μ := Measure.pi (fun _ : Fin m => D))
    (measurable_pi_apply (X := fun _ : Fin m => X) i).aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at e
  exact e.symm

/-- Two-sided Hoeffding bound for the empirical mean of a `[0,1]`-valued function. -/
lemma hoeff {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (f : X → ℝ) (hfm : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin m => D)).real
        {S | ε < |(1 / (m : ℝ)) * ∑ j : Fin m, f (S j) - ∫ x, f x ∂D|} ≤
      2 * Real.exp (-2 * m * ε ^ 2) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set R := ∫ x, f x ∂D with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set Z : Fin m → (Fin m → X) → ℝ := fun i S => R - f (S i) with hZ
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (Z i) (1 / 4) μ := by
    intro i _
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun S : Fin m → X => f (S i))
      (a := 0) (b := 1) (hfm.comp (measurable_pi_apply i)).aemeasurable
      (Filter.Eventually.of_forall (fun S => hf01 (S i)))
    have hE : μ[fun S : Fin m → X => f (S i)] = R := by
      rw [coord_integral D f hfm i]
    rw [hE] at h1
    have h2 := h1.neg
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
      ext; simp; norm_num
    rw [hc] at h2
    convert h2 using 1
    funext S; simp [hZ]
  have hind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : Fin m => D) (X := fun _ (x : X) => R - f x)
      (fun _ => (measurable_const.sub hfm).aemeasurable)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind hsub
  have hdev : ∀ S : Fin m → X,
      (1 / (m : ℝ)) * ∑ j : Fin m, f (S j) - R = -((∑ i : Fin m, Z i S) / m) := by
    intro S
    simp only [hZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hc : ((∑ _i : Fin m, (1 / 4 : NNReal) : NNReal) : ℝ) = m / 4 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hexp : -((m : ℝ) * ε) ^ 2 / (2 * (m / 4)) = -2 * m * ε ^ 2 := by
    field_simp; ring
  have hT1 := hsum.measure_ge_le (ε := m * ε) (by positivity)
  rw [hc, hexp] at hT1
  have hT2 := hsum.neg.measure_ge_le (ε := m * ε) (by positivity)
  rw [hc, hexp] at hT2
  have hsplit : {S | ε < |(1 / (m : ℝ)) * ∑ j : Fin m, f (S j) - R|} ⊆
      {S | (m : ℝ) * ε ≤ ∑ i : Fin m, Z i S} ∪ {S | (m : ℝ) * ε ≤ (-∑ i : Fin m, Z i S)} := by
    intro S hS
    simp only [Set.mem_setOf_eq, Set.mem_union] at hS ⊢
    rw [hdev] at hS
    rcases lt_abs.1 hS with h | h
    · right
      have : ε < -(∑ i : Fin m, Z i S) / m := by rw [neg_div]; exact h
      rw [lt_div_iff₀ hmr] at this
      linarith
    · left
      rw [neg_neg, lt_div_iff₀ hmr] at h
      linarith
  calc μ.real {S | ε < |(1 / (m : ℝ)) * ∑ j : Fin m, f (S j) - R|}
      ≤ μ.real ({S | (m : ℝ) * ε ≤ ∑ i : Fin m, Z i S} ∪
          {S | (m : ℝ) * ε ≤ (-∑ i : Fin m, Z i S)}) := measureReal_mono hsplit (measure_ne_top _ _)
    _ ≤ μ.real {S | (m : ℝ) * ε ≤ ∑ i : Fin m, Z i S} +
          μ.real {S | (m : ℝ) * ε ≤ (-∑ i : Fin m, Z i S)} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * m * ε ^ 2) + Real.exp (-2 * m * ε ^ 2) := by
        have hT2' : μ.real {S | (m : ℝ) * ε ≤ (-∑ i : Fin m, Z i S)} ≤
            Real.exp (-2 * m * ε ^ 2) := by
          convert hT2 using 3
          ext S; simp [Finset.sum_neg_distrib]
        linarith [hT1, hT2']
    _ = 2 * Real.exp (-2 * m * ε ^ 2) := by ring

end FoundationsML.ModelSelection.NFCAux

open FoundationsML.ModelSelection.NFCAux in
theorem solution {Z : Type*} [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (k r : ℕ) (hr : 0 < r) (g : (Fin k → Fin r → Z) → Z → ℝ) (hg : Measurable (Function.uncurry g))
    (hb : ∀ S z, g S z ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      ((Measure.pi fun _ : Fin (k + 1) => Measure.pi fun _ : Fin r => D)
        {S | |(1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1),
              ((1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j)) -
            (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∫ z, g (Fin.removeNth i S) z ∂D| ≤
          Real.sqrt (Real.log (2 * ((k : ℝ) + 1) / δ) / (2 * r))}).toReal := by
  set ν := Measure.pi fun _ : Fin r => D with hν
  set μ := Measure.pi fun _ : Fin (k + 1) => ν with hμ
  set t := Real.sqrt (Real.log (2 * ((k : ℝ) + 1) / δ) / (2 * r)) with ht
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact le_trans (by linarith) ENNReal.toReal_nonneg
  have hlog : 0 < Real.log (2 * ((k : ℝ) + 1) / δ) := by
    apply Real.log_pos
    rw [one_lt_div hδ0]
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
    linarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.log (2 * ((k : ℝ) + 1) / δ) / (2 * r) := by
    rw [ht, Real.sq_sqrt (by positivity)]
  have hbound : 2 * Real.exp (-2 * r * t ^ 2) = δ / ((k : ℝ) + 1) := by
    rw [ht2]
    have : -2 * (r : ℝ) * (Real.log (2 * ((k : ℝ) + 1) / δ) / (2 * r)) =
        -Real.log (2 * ((k : ℝ) + 1) / δ) := by field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  -- the deviation function on (fold, other folds)
  set G : (Fin r → Z) × (Fin k → Fin r → Z) → ℝ := fun p =>
    (1 / (r : ℝ)) * ∑ j : Fin r, g p.2 (p.1 j) - ∫ z, g p.2 z ∂D with hG
  have hGm : Measurable G := by
    apply Measurable.sub
    · apply Measurable.const_mul
      apply Finset.measurable_sum
      intro j _
      exact hg.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
    · exact ((hg.stronglyMeasurable.integral_prod_right' (ν := D)).measurable).comp measurable_snd
  set C := {p : (Fin r → Z) × (Fin k → Fin r → Z) | t < |G p|} with hC
  have hCm : MeasurableSet C := measurableSet_lt measurable_const hGm.abs
  set B : Fin (k + 1) → Set (Fin (k + 1) → Fin r → Z) := fun i =>
    {S | t < |(1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j) -
      ∫ z, g (Fin.removeNth i S) z ∂D|} with hB
  have hBC : ∀ i, B i = (MeasurableEquiv.piFinSuccAbove (fun _ => Fin r → Z) i) ⁻¹' C := by
    intro i; ext S; rfl
  have hBi : ∀ i, μ (B i) ≤ ENNReal.ofReal (δ / ((k : ℝ) + 1)) := by
    intro i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) i
    rw [hBC i, hmp.measure_preimage hCm.nullMeasurableSet, Measure.prod_apply_symm hCm]
    have hsec : ∀ S' : Fin k → Fin r → Z,
        ν ((fun x => (x, S')) ⁻¹' C) ≤ ENNReal.ofReal (δ / ((k : ℝ) + 1)) := by
      intro S'
      have hf : Measurable (g S') := hg.comp (measurable_const.prodMk measurable_id)
      have h := hoeff D (g S') hf (hb S') r hr t ht0
      rw [hbound] at h
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
      exact ENNReal.ofReal_le_ofReal h
    calc ∫⁻ S', ν ((fun x => (x, S')) ⁻¹' C) ∂(Measure.pi fun j : Fin k => ν)
        ≤ ∫⁻ _S', ENNReal.ofReal (δ / ((k : ℝ) + 1)) ∂(Measure.pi fun j : Fin k => ν) :=
          lintegral_mono hsec
      _ = ENNReal.ofReal (δ / ((k : ℝ) + 1)) := by simp
  have hBm : ∀ i, MeasurableSet (B i) := by
    intro i; rw [hBC i]; exact (MeasurableEquiv.measurable _) hCm
  have hU : μ (⋃ i, B i) ≤ ENNReal.ofReal δ := by
    calc μ (⋃ i, B i) ≤ ∑ i, μ (B i) := measure_iUnion_fintype_le μ B
      _ ≤ ∑ _i : Fin (k + 1), ENNReal.ofReal (δ / ((k : ℝ) + 1)) := Finset.sum_le_sum (fun i _ => hBi i)
      _ = ENNReal.ofReal δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp
  have hsub : (⋃ i, B i)ᶜ ⊆ {S | |(1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1),
              ((1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j)) -
            (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∫ z, g (Fin.removeNth i S) z ∂D| ≤ t} := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, hB, Set.mem_setOf_eq,
      not_lt] at hS
    simp only [Set.mem_setOf_eq]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    calc 1 / ((k : ℝ) + 1) * |∑ i : Fin (k + 1),
          ((1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j) -
            ∫ z, g (Fin.removeNth i S) z ∂D)|
        ≤ 1 / ((k : ℝ) + 1) * ∑ i : Fin (k + 1), |(1 / (r : ℝ)) * ∑ j : Fin r,
            g (Fin.removeNth i S) (S i j) - ∫ z, g (Fin.removeNth i S) z ∂D| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 1 / ((k : ℝ) + 1) * ∑ _i : Fin (k + 1), t := by
          gcongr with i; exact hS i
      _ = t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp
  have hUm : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hBm
  have hcompl : μ (⋃ i, B i)ᶜ = 1 - μ (⋃ i, B i) := prob_compl_eq_one_sub hUm
  have hge : ENNReal.ofReal (1 - δ) ≤ μ (⋃ i, B i)ᶜ := by
    rw [hcompl]
    have hfinU : μ (⋃ i, B i) ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hU _
  have hfin : μ {S | |(1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1),
              ((1 / (r : ℝ)) * ∑ j : Fin r, g (Fin.removeNth i S) (S i j)) -
            (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∫ z, g (Fin.removeNth i S) z ∂D| ≤ t} ≠ ⊤ :=
    measure_ne_top _ _
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (hge.trans (measure_mono hsub))
