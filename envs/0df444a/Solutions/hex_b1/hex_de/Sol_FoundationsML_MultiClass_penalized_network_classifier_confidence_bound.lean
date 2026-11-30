-- Prove2me | solution 1 for FoundationsML.MultiClass.penalized_network_classifier_confidence_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:52:13.673634+00:00
-- url     : https://prove2.me/submissions/c1999295-24f0-42ea-8c56-3440de08c197

import Mathlib
import Theorems.hex_da.hex_5a.Thm_FoundationsML_MultiClass_neural_network_margin_bound_adaptive_weights

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem solution {S ι N : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure (S × Bool)) [IsProbabilityMeasure P] (H : ι → S → ℝ)
    (hHm : ∀ j, Measurable (H j)) (hHb : ∃ B : ℝ, ∀ j x, |H j x| ≤ B)
    (σ : ℕ → ℝ → ℝ) (Lσ : ℕ → ℝ) (hLσ : ∀ j, 0 ≤ Lσ j)
    (hσ0 : ∀ j, σ j 0 = 0) (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lσ j * |u - v|)
    (Hf : (ℕ → ℝ) → ℕ → Set (S → ℝ)) (hHf0 : ∀ A, Hf A 0 = Set.range H)
    (hHf : ∀ A j, Hf A (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        ∑ i, |w i| ≤ A (j + 1) ∧ (∀ i, h i ∈ Hf A j) ∧
          f = fun x => σ (j + 1) (∑ i, w i * h i x)} ∪ Hf A j)
    (net : N → S → ℝ) (depth : N → ℕ) (W : N → ℕ → ℝ) (hW : ∀ f j, 0 < W f j)
    (hnet : ∀ (f : N) (A : ℕ → ℝ), (∀ j, 0 ≤ A j) →
      (∀ j ∈ Finset.Icc 1 (depth f), W f j ≤ A j) → net f ∈ Hf A (depth f))
    (α : ℝ) (hα : 1 < α) (hζ : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) < 3 / 2)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t)
    (F : Set N) (fS : (Fin n → S × Bool) → N) (hfS : ∀ Z, fS Z ∈ F) :
    let Gn : ℝ := ∫ Z, (∫ g, ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, g i * H j (Z i).1|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin n => P)
    let Λ : N → ℝ := fun f => ∏ j ∈ range (depth f), (8 * Lσ (j + 1) * W f (j + 1) + 1)
    let Γ : N → ℝ := fun f => ∑ j ∈ range (depth f),
      Real.sqrt (α / 2 * Real.log (2 + |Real.logb 2 (W f (j + 1))|))
    let crit : (Fin n → S × Bool) → N → ℝ := fun Z f =>
      (1 / (n : ℝ)) * ((univ.filter fun i : Fin n => (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ 0).card : ℝ) +
      ⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ((univ.filter fun i : Fin n =>
          0 < (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ∧ (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ δ).card : ℝ) +
        2 * Real.sqrt (2 * Real.pi) / δ * Λ f * Gn +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n) + Γ f / Real.sqrt n)
    (∀ Z, ∀ f ∈ F, crit Z (fS Z) ≤ crit Z f) →
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Bool |
        (P {z | (if z.2 then (1 : ℝ) else -1) * net (fS Z) z.1 ≤ 0}).toReal >
        (⨅ f : F, crit Z f) + (t + 2) / Real.sqrt n} ≤
      ENNReal.ofReal (2 * (3 - 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α))⁻¹ * Real.exp (-2 * t ^ 2)) := by
  intro Gn Λ Γ crit hmin
  classical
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
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => le_max_left _ _
  have hGn : 0 ≤ Gn := integral_nonneg fun Z => integral_nonneg fun g =>
    Real.iSup_nonneg fun j => abs_nonneg _
  have hΛ : ∀ f, 0 ≤ Λ f := fun f => Finset.prod_nonneg (fun j _ => by
    have := hLσ (j+1); have := hW f (j+1); positivity)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hT := FoundationsML.MultiClass.neural_network_margin_bound_adaptive_weights P H hHm hHb σ Lσ
    hLσ hσ0 hσL Hf hHf0 hHf net depth W hW hnet φ 1 zero_le_one hφa hlip hind α hα hζ n hn t ht
  refine le_trans (measure_mono ?_) hT
  intro Z hZ
  refine ⟨fS Z, ?_⟩
  set f := fS Z with hfdef
  have hZ' : (P {z | (if z.2 then (1 : ℝ) else -1) * net f z.1 ≤ 0}).toReal >
      (⨅ g : F, crit Z g) + (t + 2) / Real.sqrt n := hZ
  haveI : Nonempty F := ⟨⟨f, hfS Z⟩⟩
  haveI : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, by norm_num, le_rfl⟩⟩
  have h1 : crit Z f ≤ ⨅ g : F, crit Z g := le_ciInf (fun g => hmin Z g.1 g.2)
  -- termwise ramp comparison
  have hramp : ∀ δ : Set.Ioc (0 : ℝ) 1,
      ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) ≤ ((univ.filter fun i : Fin n => (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ 0).card : ℝ) +
        ((univ.filter fun i : Fin n => 0 < (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ∧ (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ δ).card : ℝ) := by
    intro δ
    have hδ : (0 : ℝ) < δ := δ.2.1
    rw [card_filter, card_filter]; push_cast
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    set u := (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1
    by_cases hu : u ≤ δ
    · have : φ (u / δ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      by_cases hu0 : u ≤ 0
      · rw [if_pos hu0]; have : (0:ℝ) ≤ if 0 < u ∧ u ≤ δ then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · rw [if_neg hu0, if_pos ⟨lt_of_not_ge hu0, hu⟩]; linarith
    · have h1 : 1 < u / δ := by rw [lt_div_iff₀ hδ]; linarith
      have : φ (u / δ) ≤ 0 := max_le le_rfl ((min_le_right _ _).trans (by linarith))
      have : (0:ℝ) ≤ (if u ≤ 0 then 1 else 0) + (if 0 < u ∧ u ≤ δ then 1 else 0) := by
        split_ifs <;> norm_num
      linarith
  have hbdd : BddBelow (Set.range fun δ : Set.Ioc (0 : ℝ) 1 => ((1 / (n : ℝ)) *
      ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) + 2 * Real.sqrt (2 * Real.pi) * 1 / δ * Λ f * Gn +
      Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨δ, rfl⟩
    have hδ : (0:ℝ) < δ := δ.2.1
    have := sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin n))) => hφ0 ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ))
    have := hΛ f
    positivity
  have h2 : (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
      ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) + 2 * Real.sqrt (2 * Real.pi) * 1 / δ * Λ f * Gn +
      Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + Γ f / Real.sqrt n ≤ crit Z f := by
    show _ ≤ (1 / (n : ℝ)) * ((univ.filter fun i : Fin n => (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ 0).card : ℝ) + _
    have : (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
        ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) + 2 * Real.sqrt (2 * Real.pi) * 1 / δ * Λ f * Gn +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + Γ f / Real.sqrt n -
        (1 / (n : ℝ)) * ((univ.filter fun i : Fin n => (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ 0).card : ℝ) ≤
        ⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ((univ.filter fun i : Fin n =>
          0 < (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ∧ (if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 ≤ δ).card : ℝ) +
        2 * Real.sqrt (2 * Real.pi) / δ * Λ f * Gn +
        Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n) + Γ f / Real.sqrt n) := by
      refine le_ciInf fun δ => ?_
      have hle := ciInf_le hbdd δ
      have hr := hramp δ
      have hn' : (0:ℝ) < 1 / (n:ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hr hn'.le
      have e : 2 * Real.sqrt (2 * Real.pi) * 1 / (δ:ℝ) * Λ f * Gn =
          2 * Real.sqrt (2 * Real.pi) / δ * Λ f * Gn := by ring
      rw [mul_add] at hm
      linarith
    linarith
  show (P {z | (if z.2 then (1 : ℝ) else -1) * net f z.1 ≤ 0}).toReal >
    (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) *
      ∑ i, φ ((if (Z i).2 then (1 : ℝ) else -1) * net f (Z i).1 / δ) + 2 * Real.sqrt (2 * Real.pi) * 1 / δ * Λ f * Gn +
      Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + (Γ f + t + 2) / Real.sqrt n
  have e2 : (Γ f + t + 2) / Real.sqrt n = Γ f / Real.sqrt n + (t + 2) / Real.sqrt n := by ring
  rw [e2]
  simp only [gt_iff_lt] at hZ' ⊢
  linarith
