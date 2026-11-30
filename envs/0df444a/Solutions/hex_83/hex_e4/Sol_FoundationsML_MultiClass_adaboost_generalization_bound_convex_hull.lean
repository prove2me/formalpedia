-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_generalization_bound_convex_hull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:18.84497+00:00
-- url     : https://prove2.me/submissions/edd6797b-3227-433f-8815-ba61dd8f7ab3

import Mathlib
import Theorems.hex_c4.hex_c8.Thm_FoundationsML_MultiClass_margin_bound_convex_hull_rademacher
import Theorems.hex_98.hex_64.Thm_FoundationsML_MultiClass_adaboost_margin_cost_exponential_product_bound
import Definitions.hex_4e.hex_5a.Def_FoundationsML_Boosting_AdaBoostNormalizedEnsemble

open MeasureTheory ProbabilityTheory Finset Filter Topology FoundationsML.Boosting

namespace KPADAAux

lemma inv_min_eq_max (A : ℝ) (hA : 0 < A) : 1 / min (1 / A) 1 = max A 1 := by
  rcases le_total A 1 with h | h
  · rw [min_eq_right (by rw [le_div_iff₀ hA]; linarith), max_eq_right h, div_one]
  · rw [min_eq_left (by rw [div_le_iff₀ hA]; linarith), max_eq_left h, one_div_one_div]

lemma alpha_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : 0 ≤ AdaBoostAlpha ε := by
  unfold AdaBoostAlpha
  refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  rw [le_div_iff₀ h0]; linarith

lemma alpha_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : 0 < AdaBoostAlpha ε := by
  unfold AdaBoostAlpha
  refine mul_pos (by norm_num) (Real.log_pos ?_)
  rw [lt_div_iff₀ h0]; linarith

end KPADAAux

open KPADAAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hH : ∀ j x, H j x = 1 ∨ H j x = -1)
    (n : ℕ) (hn : 0 < n) (T : ℕ) (wl : (Fin n → S × Bool) → ℕ → ι)
    (hε : ∀ Z : Fin n → S × Bool, ∀ t < T,
      0 < AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t ∧
      AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t ≤ 1 / 2)
    (hlt : ∀ Z : Fin n → S × Bool, ∃ t < T,
      AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t < 1 / 2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let Rn : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => P)
    let e : (Fin n → S × Bool) → ℕ → ℝ := fun Z t =>
      AdaBoostEpsilon (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) t
    let fS : (Fin n → S × Bool) → S → ℝ := fun Z =>
      AdaBoostNormalizedEnsemble (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1)
        (fun t => H (wl Z t)) T
    let Q : (Fin n → S × Bool) → ℝ := fun Z =>
      ∏ t ∈ range T, Real.sqrt ((1 - e Z t) / e Z t)
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool |
        (P {z | (if z.2 then (1 : ℝ) else -1) * fS Z z.1 ≤ 0}).toReal >
        ∏ t ∈ range T, 2 * Real.sqrt (e Z t * (1 - e Z t)) + 8 * max (Real.log (Q Z)) 1 * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 * max (Real.log (Q Z)) 1)) / n) +
          Real.sqrt (1 / 2 * Real.log (2 / α)) / Real.sqrt n} ≤
      ENNReal.ofReal α := by
  intro Rn e fS Q
  have hy : ∀ (Z : Fin n → S × Bool) (i : Fin n),
      (if (Z i).2 then (1 : ℝ) else -1) = 1 ∨ (if (Z i).2 then (1 : ℝ) else -1) = -1 :=
    fun Z i => by split_ifs <;> simp
  by_cases hne : Nonempty (Fin n → S × Bool)
  swap
  · rw [not_nonempty_iff] at hne
    simp [Set.eq_empty_of_isEmpty]
  obtain ⟨Z0⟩ := hne
  have hk0 := FoundationsML.MultiClass.adaboost_margin_cost_exponential_product_bound hn
    (fun i => (Z0 i).1) (fun i => if (Z0 i).2 then (1 : ℝ) else -1) (hy Z0) T
    (fun t => H (wl Z0 t)) (fun t _ x => hH _ x) (hε Z0)
  obtain ⟨⟨hφa, hφ1, hφlip, -⟩, -⟩ := hk0
  set φ : ℝ → ℝ := fun u => Real.exp (-max u 0) with hφdef
  have hlip : ∀ x y, |φ x - φ y| ≤ 1 * |x - y| := fun x y => by rw [one_mul]; exact hφlip x y
  have hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x := by
    intro x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)]; exact hφ1 x hx
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]
      exact (Real.exp_pos _).le
  have hlog : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  set t : ℝ := Real.sqrt (1 / 2 * Real.log (2 / α)) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hexp : 2 * Real.exp (-2 * t ^ 2) = α := by
    rw [htdef, Real.sq_sqrt (by positivity),
      show -2 * (1 / 2 * Real.log (2 / α)) = -Real.log (2 / α) by ring, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  have hK := FoundationsML.MultiClass.margin_bound_convex_hull_rademacher P H hHm
    ⟨1, fun j x => by rcases hH j x with h | h <;> simp [h]⟩ φ 1 zero_le_one hφa hlip hind
    n hn t ht
  have hK' : (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ {f : S → ℝ | ∃ fN : ℕ → S → ℝ,
        (∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x))) ∧
        ∀ N, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, h j ∈ Set.range H) ∧ fN N = ∑ j, w j • h j},
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) + 8 * 1 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := hK
  rw [hexp] at hK'
  refine (measure_mono ?_).trans hK'
  have hRn0 : 0 ≤ Rn := integral_nonneg fun X => mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  intro Z hZ
  have hk := FoundationsML.MultiClass.adaboost_margin_cost_exponential_product_bound hn
    (fun i => (Z i).1) (fun i => if (Z i).2 then (1 : ℝ) else -1) (hy Z) T
    (fun t => H (wl Z t)) (fun t _ x => hH _ x) (hε Z)
  dsimp only at hk
  obtain ⟨-, hPn, hprod, hAlog⟩ := hk
  set A : ℝ := ∑ t ∈ range T, AdaBoostAlpha (e Z t) with hAdef
  have hα0' : ∀ t ∈ range T, 0 ≤ AdaBoostAlpha (e Z t) := fun t ht =>
    alpha_nonneg (hε Z t (mem_range.1 ht)).1 (hε Z t (mem_range.1 ht)).2
  have hApos : 0 < A := by
    obtain ⟨t0, ht0, hlt0⟩ := hlt Z
    exact sum_pos' hα0' ⟨t0, mem_range.2 ht0, alpha_pos (hε Z t0 ht0).1 hlt0⟩
  have hAQ : A = Real.log (Q Z) := hAlog
  -- fS Z is a convex combination of base classifiers
  have hfC : fS Z = ∑ t : Fin T, (AdaBoostAlpha (e Z t) / A) • H (wl Z t) := by
    funext x
    simp only [fS, AdaBoostNormalizedEnsemble, AdaBoostEnsemble, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun t => AdaBoostAlpha (e Z t) * H (wl Z t) x) T,
      sum_div]
    exact sum_congr rfl fun t _ => by ring
  refine ⟨fS Z, ⟨fun _ => fS Z, fun x => tendsto_const_nhds, fun N =>
    ⟨T, fun t => AdaBoostAlpha (e Z t) / A, fun t => H (wl Z t),
      fun t => div_nonneg (hα0' t (mem_range.2 t.2)) hApos.le, ?_, fun t => ⟨_, rfl⟩, hfC⟩⟩, ?_⟩
  · rw [← sum_div, Fin.sum_univ_eq_sum_range (fun t => AdaBoostAlpha (e Z t)) T, div_self hApos.ne']
  -- the value at δ₀ = min (1/A) 1
  set δ0 : ℝ := min (1 / A) 1 with hδ0
  have hδ0pos : 0 < δ0 := lt_min (by positivity) one_pos
  have hbdd : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 =>
      (1 / (n : ℝ)) * ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * fS Z (Z i).1 / δ) +
        8 * 1 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * fS Z (Z i).1 / δ) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => (Real.exp_pos _).le)
    have h2 : 0 ≤ 8 * 1 / (δ : ℝ) * Rn := mul_nonneg (div_nonneg (by norm_num) δ.2.1.le) hRn0
    have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / δ)) / n)
    linarith
  have hle := ciInf_le hbdd ⟨δ0, hδ0pos, min_le_right _ _⟩
  have hinv : 1 / δ0 = max (Real.log (Q Z)) 1 := by rw [hδ0, inv_min_eq_max A hApos, hAQ]
  have h8 : 8 * 1 / δ0 * Rn = 8 * max (Real.log (Q Z)) 1 * Rn := by
    rw [← hinv]; ring
  have h2δ : 2 / δ0 = 2 * max (Real.log (Q Z)) 1 := by rw [← hinv]; ring
  have hPn' : (1 / (n : ℝ)) * ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * fS Z (Z i).1 / δ0) ≤
      ∏ t ∈ range T, 2 * Real.sqrt (e Z t * (1 - e Z t)) := by
    rw [← hprod]; exact hPn
  have hZ' : (P {z | (if z.2 then (1 : ℝ) else -1) * fS Z z.1 ≤ 0}).toReal >
      ∏ t ∈ range T, 2 * Real.sqrt (e Z t * (1 - e Z t)) + 8 * max (Real.log (Q Z)) 1 * Rn +
        Real.sqrt (Real.log (Real.logb 2 (2 * max (Real.log (Q Z)) 1)) / n) + t / Real.sqrt n := hZ
  simp only [gt_iff_lt] at hZ' ⊢
  simp only [h8, h2δ] at hle
  linarith
