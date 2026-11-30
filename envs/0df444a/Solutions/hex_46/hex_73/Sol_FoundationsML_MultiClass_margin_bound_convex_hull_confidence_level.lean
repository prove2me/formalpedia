-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_convex_hull_confidence_level
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:11:09.34894+00:00
-- url     : https://prove2.me/submissions/365fec75-52dc-48d3-afb6-e909b2720d39

import Mathlib
import Theorems.hex_c4.hex_c8.Thm_FoundationsML_MultiClass_margin_bound_convex_hull_rademacher

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KPT12CAux

lemma card_filter_real {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) = ∑ i, if p i then (1 : ℝ) else 0 := by
  rw [card_filter]; push_cast; rfl

lemma ramp_le (u δ : ℝ) (hδ : 0 < δ) :
    max 0 (min 1 (1 - u / δ)) ≤ if u ≤ δ then (1 : ℝ) else 0 := by
  split_ifs with h
  · exact max_le zero_le_one (min_le_left _ _)
  · have : 1 < u / δ := by rw [lt_div_iff₀ hδ]; linarith
    exact max_le le_rfl ((min_le_right _ _).trans (by linarith))

end KPT12CAux

open KPT12CAux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let Rn : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => P)
    let C : Set (S → ℝ) := {f | ∃ fN : ℕ → S → ℝ,
        (∀ x, Tendsto (fun N => fN N x) atTop (𝓝 (f x))) ∧
        ∀ N, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, h j ∈ Set.range H) ∧ fN N = ∑ j, w j • h j}
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ C,
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ((univ.filter fun i : Fin n =>
            (if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 ≤ δ).card : ℝ) + 8 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) +
        Real.sqrt (1 / 2 * Real.log (2 / α)) / Real.sqrt n} ≤
      ENNReal.ofReal α := by
  intro Rn C
  set φ : ℝ → ℝ := fun u => max 0 (min 1 (1 - u)) with hφdef
  have hφa : Antitone φ := fun a b hab =>
    max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hlip : ∀ x y, |φ x - φ y| ≤ 1 * |x - y| := by
    intro x y
    rw [one_mul]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) (le_of_eq ?_))
    rw [abs_sub_comm]; congr 1; ring
  have hind : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ x := by
    intro x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)]
      show (1 : ℝ) ≤ max 0 (min 1 (1 - x))
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]
      exact le_max_left _ _
  have hlog : 0 < Real.log (2 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  set t : ℝ := Real.sqrt (1 / 2 * Real.log (2 / α)) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hexp : 2 * Real.exp (-2 * t ^ 2) = α := by
    rw [htdef, Real.sq_sqrt (by positivity),
      show -2 * (1 / 2 * Real.log (2 / α)) = -Real.log (2 / α) by ring, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  have hK := FoundationsML.MultiClass.margin_bound_convex_hull_rademacher P H hHm hHb φ 1
    zero_le_one hφa hlip hind n hn t ht
  have hK' : (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool | ∃ f ∈ C,
        (P {z | (if z.2 then (1 : ℝ) else -1) * f z.1 ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) + 8 * 1 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := hK
  rw [hexp] at hK'
  refine (measure_mono ?_).trans hK'
  have hRn0 : 0 ≤ Rn := integral_nonneg fun X => mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  rintro Z ⟨f, hf, hp⟩
  refine ⟨f, hf, ?_⟩
  have hbdd : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 =>
      (1 / (n : ℝ)) * ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) +
        8 * 1 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => le_max_left _ _)
    have h2 : 0 ≤ 8 * 1 / (δ : ℝ) * Rn := mul_nonneg (div_nonneg (by norm_num) δ.2.1.le) hRn0
    have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / δ)) / n)
    linarith
  have hle : (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
          ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 / δ) + 8 * 1 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) ≤
      ⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ((univ.filter fun i : Fin n =>
            (if (Z i).2 then (1 : ℝ) else -1) * f (Z i).1 ≤ δ).card : ℝ) + 8 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)) := by
    refine ciInf_mono hbdd fun δ => ?_
    have hδ : (0 : ℝ) < δ := δ.2.1
    refine add_le_add (add_le_add ?_ (le_of_eq (by ring))) le_rfl
    rw [card_filter_real]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ramp_le _ _ hδ) (by positivity)
  have hp' := hp
  simp only [gt_iff_lt] at hp' ⊢
  linarith
