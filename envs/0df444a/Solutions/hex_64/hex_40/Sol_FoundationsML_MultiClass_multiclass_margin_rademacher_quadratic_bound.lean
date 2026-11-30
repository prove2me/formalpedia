-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_margin_rademacher_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:14:03.791991+00:00
-- url     : https://prove2.me/submissions/f83fae80-c78f-4a68-8544-2addfff44dc3

import Mathlib
import Theorems.hex_5c.hex_20.Thm_FoundationsML_MultiClass_rademacher_max_class_bound

open Finset FoundationsML.MultiClass

namespace KPT11Aux

def sg (b : Bool) : ℝ := if b then 1 else -1

def Z {n : ℕ} (s : Fin n → Bool) (g : Fin n → ℝ) : ℝ := ∑ j, sg (s j) * g j

lemma Z_add {n : ℕ} (s : Fin n → Bool) (g h : Fin n → ℝ) : Z s (g + h) = Z s g + Z s h := by
  simp only [Z, Pi.add_apply, mul_add, sum_add_distrib]

lemma Z_sub {n : ℕ} (s : Fin n → Bool) (g h : Fin n → ℝ) : Z s (g - h) = Z s g - Z s h := by
  simp only [Z, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma Z_smul {n : ℕ} (s : Fin n → Bool) (c : ℝ) (g : Fin n → ℝ) : Z s (c • g) = c * Z s g := by
  simp only [Z, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma Z_sum {n : ℕ} {γ : Type*} (T : Finset γ) (s : Fin n → Bool) (g : γ → Fin n → ℝ) :
    Z s (∑ c ∈ T, g c) = ∑ c ∈ T, Z s (g c) := by
  simp only [Z, Finset.sum_apply, mul_sum]; rw [sum_comm]

/-- sign change along a fixed pattern `σ` -/
def xs {n : ℕ} (σ s : Fin n → Bool) : Fin n → Bool := fun j => xor (s j) (σ j)

lemma sum_xs {n : ℕ} (σ : Fin n → Bool) (F : (Fin n → Bool) → ℝ) :
    ∑ s : Fin n → Bool, F (xs σ s) = ∑ s : Fin n → Bool, F s := by
  have hinv : Function.Involutive (xs σ) := by
    intro s; funext j; simp [xs]
  exact Fintype.sum_bijective _ hinv.bijective _ _ (fun _ => rfl)

lemma Z_xs {n : ℕ} (σ s : Fin n → Bool) (g : Fin n → ℝ) :
    Z (xs σ s) g = Z s (fun j => sg (!σ j) * g j) := by
  simp only [Z, xs]; refine sum_congr rfl fun j _ => ?_
  cases s j <;> cases σ j <;> simp [sg]

lemma sup_abs_le {γ : Type*} [Fintype γ] [Nonempty γ] (u v : γ → ℝ) :
    (univ.sup' univ_nonempty fun c => |u c + v c|) ≤
      (univ.sup' univ_nonempty fun c => |u c|) + univ.sup' univ_nonempty fun c => |v c| :=
  sup'_le _ _ fun c _ => (abs_add_le _ _).trans
    (add_le_add (le_sup' (fun c => |u c|) (mem_univ c)) (le_sup' (fun c => |v c|) (mem_univ c)))

end KPT11Aux

open KPT11Aux

theorem solution {n l : ℕ} {S κ : Type*} [Fintype κ] [Nonempty κ]
    (f : κ → S → Fin (l + 2) → ℝ) (x : Fin n → S) (y : Fin n → Fin (l + 2)) :
    -- margin of the labeled example `(x, y)` for the scoring function `f a`
    let m : κ → S → Fin (l + 2) → ℝ := fun a x' y' =>
      f a x' y' - univ.sup' univ_nonempty fun r : Fin (l + 1) => f a x' (y'.succAbove r)
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun a =>
        |∑ j, (if s j then 1 else -1) * m a (x j) (y j)|) ≤
      ((l + 2) * (2 * (l + 2) - 1)) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        univ.sup' univ_nonempty (fun ay : κ × Fin (l + 2) =>
          |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|)) := by
  intro m
  have hsg : ∀ b : Bool, (if b then (1 : ℝ) else -1) = sg b := fun _ => rfl
  simp only [hsg]
  set R : ℝ := ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun ay : κ × Fin (l + 2) =>
    |Z s (fun j => f ay.1 (x j) ay.2)|) with hR
  -- (i) fixed label
  have hfix : ∀ yy : Fin (l + 2), ∑ s : Fin n → Bool, univ.sup' univ_nonempty
      (fun a => |Z s (fun j => m a (x j) yy)|) ≤ (2 * (l + 2) - 1) * R := by
    intro yy
    have hsplit : ∀ s : Fin n → Bool, univ.sup' univ_nonempty (fun a => |Z s (fun j => m a (x j) yy)|) ≤
        univ.sup' univ_nonempty (fun ay : κ × Fin (l + 2) => |Z s (fun j => f ay.1 (x j) ay.2)|) +
        univ.sup' univ_nonempty (fun c : Fin (l + 1) → κ × Fin (l + 2) =>
          |Z s (fun j => univ.sup' univ_nonempty fun r => f (c r).1 (x j) (c r).2)|) := by
      intro s
      have e : ∀ a, Z s (fun j => m a (x j) yy) = Z s (fun j => f a (x j) yy) +
          -Z s (fun j => univ.sup' univ_nonempty fun r : Fin (l + 1) => f a (x j) (yy.succAbove r)) := by
        intro a; rw [← sub_eq_add_neg, ← Z_sub]; rfl
      simp_rw [e]
      refine (sup_abs_le _ _).trans (add_le_add ?_ ?_)
      · exact sup'_le _ _ fun a _ => le_sup' (fun ay : κ × Fin (l + 2) =>
          |Z s (fun j => f ay.1 (x j) ay.2)|) (mem_univ (a, yy))
      · refine sup'_le _ _ fun a _ => ?_
        rw [abs_neg]
        exact le_sup' (fun c : Fin (l + 1) → κ × Fin (l + 2) =>
          |Z s (fun j => univ.sup' univ_nonempty fun r => f (c r).1 (x j) (c r).2)|)
          (mem_univ (fun r => (a, yy.succAbove r)))
    have hL2 := (rademacher_max_class_bound (n := n) l
      (fun ay : κ × Fin (l + 2) => fun j => f ay.1 (x j) ay.2)).2
    simp only [hsg] at hL2
    have hL2' : ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun c : Fin (l + 1) → κ × Fin (l + 2) =>
        |Z s (fun j => univ.sup' univ_nonempty fun r => f (c r).1 (x j) (c r).2)|) ≤
        2 * (l + 1) * R := by
      rw [hR]
      have := hL2
      rw [mul_left_comm] at this
      exact le_of_mul_le_mul_left this (by positivity)
    have := sum_le_sum fun s (_ : s ∈ univ) => hsplit s
    rw [sum_add_distrib] at this
    have e2 : (2 * ((l : ℝ) + 2) - 1) = 1 + 2 * (l + 1) := by ring
    rw [e2]; linarith
  -- (ii) + (iii) the labels
  have hlab : ∀ s : Fin n → Bool, univ.sup' univ_nonempty (fun a => |Z s (fun j => m a (x j) (y j))|) ≤
      ∑ yy : Fin (l + 2), (univ.sup' univ_nonempty (fun a =>
        |Z (xs (fun j => !decide (y j = yy)) s) (fun j => m a (x j) yy)|) / 2 +
        univ.sup' univ_nonempty (fun a => |Z s (fun j => m a (x j) yy)|) / 2) := by
    intro s
    refine sup'_le _ _ fun a _ => ?_
    have e : Z s (fun j => m a (x j) (y j)) = ∑ yy : Fin (l + 2),
        (Z (xs (fun j => !decide (y j = yy)) s) (fun j => m a (x j) yy) / 2 +
          Z s (fun j => m a (x j) yy) / 2) := by
      have : (fun j => m a (x j) (y j)) = ∑ yy : Fin (l + 2),
          fun j => (if y j = yy then 1 else 0) * m a (x j) yy := by
        funext j; simp [Finset.sum_apply]
      rw [this, Z_sum]
      refine sum_congr rfl fun yy _ => ?_
      rw [Z_xs]
      simp only [Z, ← add_div, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : y j = yy <;> simp [h, sg]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun yy _ => ?_)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (le_sup' (fun a =>
        |Z (xs (fun j => !decide (y j = yy)) s) (fun j => m a (x j) yy)|) (mem_univ a)) (by norm_num)
    · rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (le_sup' (fun a => |Z s (fun j => m a (x j) yy)|)
        (mem_univ a)) (by norm_num)
  have htot := sum_le_sum fun s (_ : s ∈ univ) => hlab s
  rw [sum_comm] at htot
  have hyy : ∀ yy : Fin (l + 2), ∑ s : Fin n → Bool,
      (univ.sup' univ_nonempty (fun a => |Z (xs (fun j => !decide (y j = yy)) s) (fun j => m a (x j) yy)|) / 2 +
        univ.sup' univ_nonempty (fun a => |Z s (fun j => m a (x j) yy)|) / 2) =
      ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun a => |Z s (fun j => m a (x j) yy)|) := by
    intro yy
    rw [sum_add_distrib, ← sum_div, ← sum_div,
      sum_xs (fun j => !decide (y j = yy))
        (fun s => univ.sup' univ_nonempty (fun a => |Z s (fun j => m a (x j) yy)|))]
    ring
  simp_rw [hyy] at htot
  have h2 := sum_le_sum fun yy (_ : yy ∈ univ) => hfix yy
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have key : ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun a => |Z s (fun j => m a (x j) (y j))|) ≤
      ((l + 2) * (2 * (l + 2) - 1)) * R := by
    push_cast at h2 ⊢
    nlinarith
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (2 ^ n)⁻¹)
  rw [hR] at this
  simp only [Z] at this
  exact this.trans (le_of_eq (by ring))
