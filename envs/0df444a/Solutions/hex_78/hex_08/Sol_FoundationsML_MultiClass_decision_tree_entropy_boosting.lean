-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_entropy_boosting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:50:28.007285+00:00
-- url     : https://prove2.me/submissions/d5fc3423-e880-4909-a255-4ab06138aba7

import Mathlib
import Theorems.hex_db.hex_92.Thm_FoundationsML_MultiClass_decision_tree_entropy_inverse_bound_corrected
import Theorems.hex_ff.hex_cf.Thm_FoundationsML_MultiClass_decision_tree_entropy_criterion_recurrence

open FoundationsML.MultiClass

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ → ℕ)
    (w q : (t : ℕ) → Fin (n t) → ℝ) (hw0 : ∀ t l, 0 ≤ w t l) (hw1 : ∀ t, ∑ l, w t l = 1)
    (hq0 : ∀ t l, 0 ≤ q t l) (hq1 : ∀ t l, q t l ≤ 1)
    (hstep : ∀ t, 1 ≤ t →
      ∑ l, w (t + 1) l * (-q (t + 1) l * Real.logb 2 (q (t + 1) l) -
          (1 - q (t + 1) l) * Real.logb 2 (1 - q (t + 1) l)) ≤
        ∑ l, w t l * (-q t l * Real.logb 2 (q t l) - (1 - q t l) * Real.logb 2 (1 - q t l)) -
          γ ^ 2 * (∑ l, w t l * min (q t l) (1 - q t l)) / (2 * t)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t →
      (1 / ε) ^ (4 * Real.logb 2 (4 / ε) / γ ^ 2) ≤ (t : ℝ) →
      ∑ l, w t l * min (q t l) (1 - q t l) ≤
          ∑ l, w t l * (-q t l * Real.logb 2 (q t l) - (1 - q t l) * Real.logb 2 (1 - q t l)) ∧
        ∑ l, w t l * (-q t l * Real.logb 2 (q t l) - (1 - q t l) * Real.logb 2 (1 - q t l)) ≤ ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- normalized entropy
  set h : ℝ → ℝ := fun x => -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) with hhdef
  have hb : ∀ x, h x = Real.binEntropy x / Real.log 2 := by
    intro x
    simp only [hhdef, Real.binEntropy, Real.logb, Real.log_inv]
    ring
  have hsymm : ∀ x, h (min x (1 - x)) = h x := by
    intro x
    rcases le_total x (1 - x) with hx | hx
    · rw [min_eq_left hx]
    · rw [min_eq_right hx, hb, hb, Real.binEntropy_one_sub]
  have hconc := Real.strictConcave_binEntropy.concaveOn
  -- per-leaf facts about m = min(q, 1-q)
  have hm0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ min x (1 - x) := fun x h0 h1 =>
    le_min h0 (by linarith)
  have hm2 : ∀ x : ℝ, min x (1 - x) ≤ 1 / 2 := by
    intro x
    rcases le_total x (1 - x) with hx | hx
    · rw [min_eq_left hx]; linarith
    · rw [min_eq_right hx]; linarith
  -- h(m) ≥ 2m for m ∈ [0, 1/2]
  have hlin : ∀ m : ℝ, 0 ≤ m → m ≤ 1 / 2 → 2 * m ≤ h m := by
    intro m h0 h1
    have := hconc.2 (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show (2⁻¹:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show (0:ℝ) ≤ 1 - 2 * m by linarith) (show (0:ℝ) ≤ 2 * m by linarith)
      (by ring)
    simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv, mul_zero,
      zero_add] at this
    have e : 2 * m * 2⁻¹ = m := by ring
    rw [e] at this
    rw [hb, le_div_iff₀ hL]; linarith
  have hle1 : ∀ x : ℝ, h x ≤ 1 := by
    intro x; rw [hb, div_le_one hL]; exact Real.binEntropy_le_log_two
  -- Abbreviations
  set G : ℕ → ℝ := fun t => ∑ l, w t l * h (q t l) with hGdef
  set E : ℕ → ℝ := fun t => ∑ l, w t l * min (q t l) (1 - q t l) with hEdef
  have hE0 : ∀ t, 0 ≤ E t := fun t =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hw0 t l) (hm0 _ (hq0 t l) (hq1 t l))
  have hE2 : ∀ t, E t ≤ 1 / 2 := by
    intro t
    calc E t ≤ ∑ l, w t l * (1 / 2) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hm2 _) (hw0 t l)
      _ = 1 / 2 := by rw [← Finset.sum_mul, hw1]; ring
  -- Jensen: G t ≤ h (E t)
  have hjensen : ∀ t, G t ≤ h (E t) := by
    intro t
    have hj := hconc.le_map_sum (t := Finset.univ) (w := w t)
      (p := fun l => min (q t l) (1 - q t l)) (fun l _ => hw0 t l) (hw1 t)
      (fun l _ => ⟨hm0 _ (hq0 t l) (hq1 t l), by linarith [hm2 (q t l)]⟩)
    simp only [smul_eq_mul] at hj
    have e : G t = (∑ l, w t l * Real.binEntropy (min (q t l) (1 - q t l))) / Real.log 2 := by
      simp only [hGdef, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hsymm, hb]; ring
    rw [e, hb]
    exact div_le_div_of_nonneg_right hj hL.le
  have hG0 : ∀ t, 0 ≤ G t := by
    intro t
    refine Finset.sum_nonneg fun l _ => mul_nonneg (hw0 t l) ?_
    rw [← hsymm]
    have := hlin _ (hm0 _ (hq0 t l) (hq1 t l)) (hm2 _)
    linarith [hm0 _ (hq0 t l) (hq1 t l)]
  have hGle1 : ∀ t, G t ≤ 1 := fun t => le_trans (hjensen t) (hle1 _)
  have hEG : ∀ t, E t ≤ G t := by
    intro t
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hw0 t l)
    rw [← hsymm]
    have := hlin _ (hm0 _ (hq0 t l) (hq1 t l)) (hm2 _)
    linarith [hm0 _ (hq0 t l) (hq1 t l)]
  -- φ(y) = y / (2 log₂(4/y)) is monotone on [0,1]
  have hphi_mono : ∀ y z, 0 < y → y ≤ z → z ≤ 1 →
      y / (2 * Real.logb 2 (4 / y)) ≤ z / (2 * Real.logb 2 (4 / z)) := by
    intro y z hy hyz hz1
    have hz : 0 < z := lt_of_lt_of_le hy hyz
    have hlz : 0 < Real.logb 2 (4 / z) := by
      apply Real.logb_pos (by norm_num); rw [lt_div_iff₀ hz]; linarith
    have hlyz : Real.logb 2 (4 / z) ≤ Real.logb 2 (4 / y) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) hy hyz)
    calc y / (2 * Real.logb 2 (4 / y)) ≤ y / (2 * Real.logb 2 (4 / z)) :=
          div_le_div_of_nonneg_left hy.le (by positivity) (by linarith)
      _ ≤ z / (2 * Real.logb 2 (4 / z)) :=
          div_le_div_of_nonneg_right hyz (by positivity)
  -- key: φ(G t) ≤ E t
  have hkey : ∀ t, G t / (2 * Real.logb 2 (4 / G t)) ≤ E t := by
    intro t
    rcases (hE0 t).lt_or_eq with hEpos | hEz
    · rcases (hG0 t).lt_or_eq with hGpos | hGz
      · have hc := decision_tree_entropy_inverse_bound_corrected (E t) hEpos (hE2 t)
        have hhE : 0 < h (E t) := lt_of_lt_of_le hGpos (hjensen t)
        calc G t / (2 * Real.logb 2 (4 / G t))
            ≤ h (E t) / (2 * Real.logb 2 (4 / h (E t))) :=
              hphi_mono _ _ hGpos (hjensen t) (hle1 _)
          _ ≤ E t := hc
      · rw [← hGz]; simp; exact hE0 t
    · have : G t ≤ 0 := by
        have := hjensen t
        rw [← hEz] at this
        simpa [hhdef] using this
      have hGz : G t = 0 := le_antisymm this (hG0 t)
      rw [hGz]; simp; exact hE0 t
  have hrec : ∀ t : ℕ, 1 ≤ t →
      G (t + 1) ≤ G t - γ ^ 2 * G t / (4 * t * Real.logb 2 (4 / G t)) := by
    intro t ht
    have hs := hstep t ht
    have htpos : (0:ℝ) < t := by exact_mod_cast ht
    have hmono : γ ^ 2 * (G t / (2 * Real.logb 2 (4 / G t))) / (2 * t) ≤ γ ^ 2 * E t / (2 * t) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (hkey t) (by positivity)
    have e : γ ^ 2 * (G t / (2 * Real.logb 2 (4 / G t))) / (2 * t) =
        γ ^ 2 * G t / (4 * t * Real.logb 2 (4 / G t)) := by ring
    rw [e] at hmono
    change G (t + 1) ≤ G t - γ ^ 2 * E t / (2 * t) at hs
    linarith
  intro ε hε0 hε1 t ht htbig
  have hfin := decision_tree_entropy_criterion_recurrence γ hγ0 hγ1 G hG0 (hGle1 1) hrec
    ε hε0 hε1 t ht htbig
  exact ⟨hEG t, hfin⟩
