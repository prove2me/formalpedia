-- Prove2me | solution 1 for GirthBethe.Sharp.ar_ordered_phi_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:57.210143+00:00
-- url     : https://prove2.me/submissions/4c986199-f1a9-4387-879b-d282c4af6208

import Mathlib
import Theorems.hex_1c.hex_ca.Thm_GirthBethe_Sharp_ar_merge_inequality
import Theorems.hex_ed.hex_ff.Thm_GirthBethe_Sharp_ar_three_point_core

open Finset

namespace GBx_ARA

noncomputable def gg (x : ℝ) : ℝ := (1 - x) * Real.log (1 - x)

noncomputable def φaux : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: l => x * Real.log (a + x) + x * Real.log (x + l.sum) - 2 * gg x + φaux (a + x) l

lemma φaux_cons (a x : ℝ) (l : List ℝ) :
    φaux a (x :: l) = x * Real.log (a + x) + x * Real.log (x + l.sum) - 2 * gg x + φaux (a + x) l := rfl

lemma merge_base (a r s : ℝ) (l2 : List ℝ) (ha : 0 ≤ a) (h2 : ∀ x ∈ l2, 0 ≤ x)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (htot : a + r + s + l2.sum = 1)
    (hγ : (r + s) ^ 2 + 3 * (r + s) ≤ 2) :
    φaux a (r :: s :: l2) ≤ φaux a ((r + s) :: l2) := by
  have hL : 0 ≤ l2.sum := List.sum_nonneg h2
  have key := GirthBethe.Sharp.ar_merge_inequality a r s l2.sum ha hr hs hL htot hγ
  have e1 : r * Real.log (a + r) - r * Real.log (a + r + s) = r * Real.log (1 - s / (a + r + s)) := by
    rcases hr.lt_or_eq with hr' | hr'
    · have h1 : 0 < a + r := by linarith
      have h2' : 0 < a + r + s := by linarith
      have : 1 - s / (a + r + s) = (a + r) / (a + r + s) := by field_simp; ring
      rw [this, Real.log_div h1.ne' h2'.ne']; ring
    · subst hr'; simp
  have e2 : s * Real.log (s + l2.sum) - s * Real.log (r + (s + l2.sum)) =
      s * Real.log (1 - r / (r + s + l2.sum)) := by
    rcases hs.lt_or_eq with hs' | hs'
    · have h1 : 0 < s + l2.sum := by linarith
      have h2' : 0 < r + s + l2.sum := by linarith
      have : 1 - r / (r + s + l2.sum) = (s + l2.sum) / (r + s + l2.sum) := by field_simp; ring
      rw [this, Real.log_div h1.ne' h2'.ne', show r + (s + l2.sum) = r + s + l2.sum by ring]; ring
    · subst hs'; simp
  simp only [φaux_cons, List.sum_cons, gg]
  have e3 : a + r + s = a + (r + s) := by ring
  rw [e3]
  have e4 : r + s + l2.sum = r + (s + l2.sum) := by ring
  have e5 : (1 - r - s) = 1 - (r + s) := by ring
  rw [e5] at key
  rw [e3] at e1 key
  rw [e4] at key e2 ⊢
  linarith [key, e1, e2, add_mul r s (Real.log (a + (r + s))),
    add_mul r s (Real.log (r + (s + l2.sum)))]

lemma merge (l1 l2 : List ℝ) (a r s : ℝ) (ha : 0 ≤ a) (h1 : ∀ x ∈ l1, 0 ≤ x)
    (h2 : ∀ x ∈ l2, 0 ≤ x) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (htot : a + l1.sum + r + s + l2.sum = 1) (hγ : (r + s) ^ 2 + 3 * (r + s) ≤ 2) :
    φaux a (l1 ++ r :: s :: l2) ≤ φaux a (l1 ++ (r + s) :: l2) := by
  induction l1 generalizing a with
  | nil => simpa using merge_base a r s l2 ha h2 hr hs (by simpa using htot) hγ
  | cons x l1 ih =>
    have hx : 0 ≤ x := h1 x (by simp)
    have ih' := ih (a + x) (by linarith) (fun y hy => h1 y (by simp [hy]))
      (by simp only [List.sum_cons] at htot; linarith)
    simp only [List.cons_append, φaux_cons]
    have : (l1 ++ r :: s :: l2).sum = (l1 ++ (r + s) :: l2).sum := by
      simp [List.sum_append, List.sum_cons]; ring
    rw [this]; linarith

lemma φ_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) : φaux 0 [x, y] ≤ Real.log 2 := by
  have hy' : y = 1 - x := by linarith
  subst hy'
  simp only [φaux, List.sum_cons, List.sum_nil, gg, zero_add, add_zero]
  have hb := Real.binEntropy_le_log_two (p := x)
  rw [Real.binEntropy] at hb
  have : x + (1 - x) = 1 := by ring
  rw [this, Real.log_one, show 1 - (1 - x) = x by ring]
  simp only [Real.log_inv] at hb
  linarith [hb]

theorem list_bound : ∀ (n : ℕ) (l : List ℝ), l.length = n → (∀ x ∈ l, 0 ≤ x) → l.sum = 1 →
    φaux 0 l ≤ Real.log 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hlen hnn hsum
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  match l, hlen, hnn, hsum with
  | [], _, _, hsum => simp at hsum
  | [x], _, _, hsum =>
    simp at hsum; subst hsum
    simp [φaux, gg]; linarith
  | [x, y], _, hnn, hsum =>
    simp at hsum
    exact φ_two x y (hnn x (by simp)) (hnn y (by simp)) (by linarith)
  | [q, r, s], hlen, hnn, hsum =>
    have hq := hnn q (by simp); have hr := hnn r (by simp); have hs := hnn s (by simp)
    simp at hsum
    by_cases h1 : (q + r) ^ 2 + 3 * (q + r) ≤ 2
    · have hm := merge [] [s] 0 q r le_rfl (by simp) (by simp [hs]) hq hr (by simp; linarith) h1
      simp at hm
      have := φ_two (q + r) s (by linarith) hs (by linarith)
      linarith
    by_cases h2 : (r + s) ^ 2 + 3 * (r + s) ≤ 2
    · have hm := merge [q] [] 0 r s le_rfl (by simp [hq]) (by simp) hr hs (by simp; linarith) h2
      simp at hm
      have := φ_two q (r + s) hq (by linarith) (by linarith)
      linarith
    push Not at h1 h2
    have hqb : q ≤ 11 / 25 := by nlinarith
    have hsb : s ≤ 11 / 25 := by nlinarith
    have core := GirthBethe.Sharp.ar_three_point_core q s hq hqb hs hsb
    have hr' : r = 1 - q - s := by linarith
    subst hr'
    simp only [φaux, List.sum_cons, List.sum_nil, gg, zero_add, add_zero]
    have e1 : q + (1 - q - s + s) = 1 := by ring
    have e2 : q + (1 - q - s) = 1 - s := by ring
    have e3 : 1 - q - s + s = 1 - q := by ring
    have e4 : q + (1 - q - s) + s = 1 := by ring
    have e5 : 1 - (1 - q - s) = q + s := by ring
    rw [e1, e4, e2, e3, e5, Real.log_one]
    ring_nf; ring_nf at core; linarith [core]
  | a :: b :: c :: d :: rest, hlen, hnn, hsum =>
    have ha := hnn a (by simp); have hb := hnn b (by simp)
    have hc := hnn c (by simp); have hd := hnn d (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ x := fun x hx => hnn x (by simp [hx])
    have hR : 0 ≤ rest.sum := List.sum_nonneg hrest
    simp only [List.sum_cons] at hsum
    simp only [List.length_cons] at hlen
    by_cases hab : a + b ≤ 1 / 2
    · have hm := merge [] (c :: d :: rest) 0 a b le_rfl (by simp)
        (by intro x hx; simp at hx; rcases hx with h | h | h <;> [exact h ▸ hc; exact h ▸ hd; exact hrest x h])
        ha hb (by simp; linarith) (by nlinarith)
      simp only [List.nil_append] at hm
      have := ih (rest.length + 3) (by omega) ((a + b) :: c :: d :: rest) (by simp)
        (by intro x hx; simp at hx; rcases hx with h | h | h | h
            · rw [h]; linarith
            · exact h ▸ hc
            · exact h ▸ hd
            · exact hrest x h)
        (by simp; linarith)
      linarith
    · have hcd : c + d ≤ 1 / 2 := by linarith
      have hm := merge [a, b] rest 0 c d le_rfl (by simp [ha, hb]) hrest hc hd
        (by simp; linarith) (by nlinarith)
      simp only [List.cons_append, List.nil_append] at hm
      have := ih (rest.length + 3) (by omega) (a :: b :: (c + d) :: rest) (by simp)
        (by intro x hx; simp at hx; rcases hx with h | h | h | h
            · exact h ▸ ha
            · exact h ▸ hb
            · rw [h]; linarith
            · exact hrest x h)
        (by simp; linarith)
      linarith

lemma sum_Iic_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ j ∈ Iic k.succ, f j = f 0 + ∑ j ∈ Iic k, f j.succ := by
  rw [← filter_ge_eq_Iic, ← filter_ge_eq_Iic, sum_filter, sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_le_succ_iff]

lemma sum_Ici_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ j ∈ Ici k.succ, f j = ∑ j ∈ Ici k, f j.succ := by
  rw [← filter_le_eq_Ici, ← filter_le_eq_Ici, sum_filter, sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_le_succ_iff]

lemma sum_Ici_zero {n : ℕ} (f : Fin (n + 1) → ℝ) : ∑ j ∈ Ici (0 : Fin (n+1)), f j = ∑ j, f j := by
  congr 1; ext j; simp

lemma sum_Iic_zero {n : ℕ} (f : Fin (n + 1) → ℝ) : ∑ j ∈ Iic (0 : Fin (n+1)), f j = f 0 := by
  have : Iic (0 : Fin (n+1)) = {0} := by ext j; simp [Fin.le_zero_iff']
  rw [this, sum_singleton]

lemma φaux_ofFn : ∀ (n : ℕ) (p : Fin n → ℝ) (a : ℝ), φaux a (List.ofFn p) =
    (∑ k, p k * Real.log (a + ∑ j ∈ Iic k, p j)) + (∑ k, p k * Real.log (∑ j ∈ Ici k, p j)) -
      2 * ∑ k, gg (p k) := by
  intro n
  induction n with
  | zero => intro p a; simp [φaux]
  | succ n ih =>
    intro p a
    rw [List.ofFn_succ, φaux_cons, ih, List.sum_ofFn]
    simp only [Fin.sum_univ_succ, sum_Iic_succ, sum_Ici_succ, sum_Ici_zero, sum_Iic_zero]
    simp only [add_assoc, mul_add]
    ring

end GBx_ARA

open GBx_ARA in
theorem solution (n : ℕ) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) :
    (∑ k, p k * Real.log (∑ j ∈ Iic k, p j)) + (∑ k, p k * Real.log (∑ j ∈ Ici k, p j)) -
        2 * ∑ k, (1 - p k) * Real.log (1 - p k) ≤ Real.log 2 := by
  have h := list_bound n (List.ofFn p) (by simp) (by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact hp.1 i)
    (by rw [List.sum_ofFn]; exact hp.2)
  rw [φaux_ofFn] at h
  simpa [gg] using h
