-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_error_deviation_empirical_margin_band_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:45.849998+00:00
-- url     : https://prove2.me/submissions/e2a5b1aa-38d3-4b59-8506-93dbae457022

import Mathlib
import Theorems.hex_23.hex_fd.Thm_FoundationsML_MultiClass_margin_bound_data_dependent_scale
import Theorems.hex_fb.hex_cb.Thm_FoundationsML_MultiClass_margin_bound_lower_tail_data_dependent_scale

open MeasureTheory ProbabilityTheory Finset

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (hFb : ∃ B : ℝ, ∀ j x, |F j x| ≤ B) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0) +
          (8 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by
  intro Rn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hRn0 : 0 ≤ Rn := integral_nonneg fun X => mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => Real.iSup_nonneg fun j => abs_nonneg _)
  -- the two ramp functions
  let φ1 : ℝ → ℝ := fun x => max 0 (min 1 (1 - x))
  let φ2 : ℝ → ℝ := fun x => max 0 (min 1 (-x))
  have hlip1 : ∀ x y, |φ1 x - φ1 y| ≤ 1 * |x - y| := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_))
    rw [one_mul, show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]
  have hlip2 : ∀ x y, |φ2 x - φ2 y| ≤ 1 * |x - y| := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_))
    rw [one_mul, show -x - -y = -(x - y) by ring, abs_neg]
  have ha1 : Antitone φ1 := fun a b h => max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have ha2 : Antitone φ2 := fun a b h => max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hind1 : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ1 x := by
    intro x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)]
      simp only [Pi.one_apply, φ1]
      rw [min_eq_left (by linarith)]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]; exact le_max_left _ _
  have hup2 : ∀ x, φ2 x ≤ Set.indicator (Set.Iic (0 : ℝ)) 1 x := by
    intro x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)]
      simp only [Pi.one_apply, φ2]
      exact max_le zero_le_one (min_le_left _ _)
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]
      simp only [φ2]
      exact max_le le_rfl ((min_le_right _ _).trans (by linarith))
  have h2 := (FoundationsML.MultiClass.margin_bound_data_dependent_scale P F hFm hFb φ1 1 zero_le_one
    ha1 hlip1 hind1 n hn t ht).1
  have h3 := FoundationsML.MultiClass.margin_bound_lower_tail_data_dependent_scale P F hFm hFb φ2 1
    zero_le_one ha2 hlip2 hup2 n hn t ht
  -- pointwise ramp estimates
  have hp1 : ∀ (x δ : ℝ), 0 < δ → φ1 (x / δ) ≤ (if x ≤ 0 then (1 : ℝ) else 0) +
      (if |x| ≤ δ then (1 : ℝ) else 0) := by
    intro x δ hδ
    have hφ1le : φ1 (x / δ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    by_cases hx : x ≤ 0
    · rw [if_pos hx]; split_ifs <;> linarith
    · rw [if_neg hx]; push Not at hx
      by_cases hxd : x ≤ δ
      · rw [if_pos (by rw [abs_of_pos hx]; exact hxd)]; linarith
      · push Not at hxd
        have : 1 < x / δ := by rw [lt_div_iff₀ hδ]; linarith
        have h0 : φ1 (x / δ) = 0 := by
          simp only [φ1]; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
        rw [h0]; split_ifs <;> norm_num
  have hp2 : ∀ (x δ : ℝ), 0 < δ → (if x ≤ 0 then (1 : ℝ) else 0) -
      (if |x| ≤ δ then (1 : ℝ) else 0) ≤ φ2 (x / δ) := by
    intro x δ hδ
    have hφ20 : 0 ≤ φ2 (x / δ) := le_max_left _ _
    by_cases hx : x ≤ -δ
    · have : x / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
      have h1 : φ2 (x / δ) = 1 := by
        simp only [φ2]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [h1, if_pos (by linarith)]; split_ifs <;> norm_num
    · push Not at hx
      by_cases hx0 : x ≤ 0
      · rw [if_pos hx0, if_pos (by rw [abs_le]; constructor <;> linarith)]; linarith
      · rw [if_neg hx0]; split_ifs <;> linarith
  -- inclusion
  have hsub : {X : Fin n → S | ∃ j,
        |(1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0) - (P {x | F j x ≤ 0}).toReal| >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0) +
          (8 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n)))) + t / Real.sqrt n} ⊆
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ1 (F j (X i) / δ) + 8 * 1 / δ * Rn +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ∪
      {X : Fin n → S | ∃ j, (P {x | F j x ≤ 0}).toReal <
        (⨆ d : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, φ2 (F j (X i) / d) - 8 * 1 / d * Rn -
          Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n))) - t / Real.sqrt n} := by
    rintro X ⟨j, hj⟩
    set a := (1 / (n : ℝ)) * ∑ i, (if F j (X i) ≤ 0 then (1 : ℝ) else 0)
    set p := (P {x | F j x ≤ 0}).toReal
    have hbdd : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 =>
        (1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0) +
          (8 / δ * Rn + Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) := by
      refine ⟨0, ?_⟩; rintro _ ⟨δ, rfl⟩
      have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0) :=
        mul_nonneg (by positivity) (sum_nonneg fun i _ => by split_ifs <;> norm_num)
      have h2 : 0 ≤ 8 / (δ : ℝ) * Rn := mul_nonneg (div_nonneg (by norm_num) δ.2.1.le) hRn0
      have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / (δ : ℝ))) / n)
      linarith
    rcases le_or_gt p a with hpa | hpa
    · -- lower tail
      rw [abs_of_nonneg (by linarith)] at hj
      obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (show _ < a - p - t / Real.sqrt n by linarith)
      right
      refine ⟨j, ?_⟩
      have hbddA : BddAbove (Set.range fun d : Set.Ioc (0 : ℝ) 1 =>
          (1 / (n : ℝ)) * ∑ i, φ2 (F j (X i) / d) - 8 * 1 / d * Rn -
            Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n)) := by
        refine ⟨1, ?_⟩; rintro _ ⟨d, rfl⟩
        have h1 : (1 / (n : ℝ)) * ∑ i, φ2 (F j (X i) / d) ≤ 1 := by
          calc (1 / (n : ℝ)) * ∑ i, φ2 (F j (X i) / d) ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
                  max_le zero_le_one (min_le_left _ _)) (by positivity)
            _ = 1 := by
                simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp
        have h2 : 0 ≤ 8 * 1 / (d : ℝ) * Rn := mul_nonneg (div_nonneg (by norm_num) d.2.1.le) hRn0
        have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / (d : ℝ))) / n)
        linarith
      have hle := le_ciSup hbddA δ
      have hsum : a - (1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0) ≤
          (1 / (n : ℝ)) * ∑ i, φ2 (F j (X i) / δ) := by
        simp only [a]; rw [← mul_sub, ← sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hp2 _ _ δ.2.1) (by positivity)
      have e8 : 8 * 1 / (δ : ℝ) * Rn = 8 / δ * Rn := by ring
      rw [e8] at hle
      show p < _
      linarith
    · -- upper tail
      rw [abs_of_neg (by linarith)] at hj
      obtain ⟨δ, hδ⟩ := exists_lt_of_ciInf_lt (show _ < p - a - t / Real.sqrt n by linarith)
      left
      refine ⟨j, ?_⟩
      have hbddB : BddBelow (Set.range fun d : Set.Ioc (0 : ℝ) 1 =>
          (1 / (n : ℝ)) * ∑ i, φ1 (F j (X i) / d) + 8 * 1 / d * Rn +
            Real.sqrt (Real.log (Real.logb 2 (2 / d)) / n)) := by
        refine ⟨0, ?_⟩; rintro _ ⟨d, rfl⟩
        have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ1 (F j (X i) / d) :=
          mul_nonneg (by positivity) (sum_nonneg fun i _ => le_max_left _ _)
        have h2 : 0 ≤ 8 * 1 / (d : ℝ) * Rn := mul_nonneg (div_nonneg (by norm_num) d.2.1.le) hRn0
        have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / (d : ℝ))) / n)
        linarith
      have hle := ciInf_le hbddB δ
      have hsum : (1 / (n : ℝ)) * ∑ i, φ1 (F j (X i) / δ) ≤
          a + (1 / (n : ℝ)) * ∑ i, (if |F j (X i)| ≤ δ then (1 : ℝ) else 0) := by
        simp only [a]; rw [← mul_add, ← sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hp1 _ _ δ.2.1) (by positivity)
      have e8 : 8 * 1 / (δ : ℝ) * Rn = 8 / δ * Rn := by ring
      rw [e8] at hle
      show p > _
      linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) + ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) :=
        add_le_add h2 h3
    _ = ENNReal.ofReal (4 * Real.exp (-2 * t ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
