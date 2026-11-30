-- Prove2me | solution 1 for RGGThreshold.rbf52_geo
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:44:31.808701+00:00
-- url     : https://prove2.me/submissions/ffc50c3e-755c-47c9-bc4a-ba299976851e

import Mathlib
import Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn

open MeasureTheory Set RGGThreshold

namespace RBFgeo

lemma ip_succ {n : ℕ} (W : Fin n → Fin n → ℝ) (i j : Fin n) (m : ℕ) (hm : m < n) :
    ipUpTo (m + 1) W i j = ipUpTo m W i j + W i ⟨m, hm⟩ * W j ⟨m, hm⟩ := by
  unfold ipUpTo
  have : ∀ k : Fin n, (if k.val < m + 1 then W i k * W j k else 0) =
      (if k.val < m then W i k * W j k else 0) + (if k = ⟨m, hm⟩ then W i k * W j k else 0) := by
    intro k
    by_cases h1 : k.val < m
    · have h2 : k ≠ ⟨m, hm⟩ := fun h => by rw [h] at h1; simp at h1
      rw [if_pos (by omega), if_pos h1, if_neg h2, add_zero]
    · by_cases h3 : k = ⟨m, hm⟩
      · subst h3; simp
      · have : ¬ k.val < m + 1 := by
          intro h; apply h3; ext; simp; omega
        rw [if_neg this, if_neg h1, if_neg h3, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma rres_succ {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (m : ℕ) (hm : m < n) :
    rres t i (m + 1) = rres t i m * Real.sqrt (1 - t i ⟨m, hm⟩ ^ 2) := by
  unfold rres
  have : ∀ l : Fin n, (if l.val < m + 1 then Real.sqrt (1 - t i l ^ 2) else 1) =
      (if l.val < m then Real.sqrt (1 - t i l ^ 2) else 1) *
        (if l = ⟨m, hm⟩ then Real.sqrt (1 - t i l ^ 2) else 1) := by
    intro l
    by_cases h1 : l.val < m
    · have h2 : l ≠ ⟨m, hm⟩ := fun h => by rw [h] at h1; simp at h1
      rw [if_pos (by omega), if_pos h1, if_neg h2, mul_one]
    · by_cases h3 : l = ⟨m, hm⟩
      · subst h3; simp
      · have : ¬ l.val < m + 1 := by
          intro h; apply h3; ext; simp; omega
        rw [if_neg this, if_neg h1, if_neg h3, mul_one]
  rw [Finset.prod_congr rfl (fun l _ => this l), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

lemma rres_zero {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) : rres t i 0 = 1 := by
  unfold rres; simp

lemma ip_zero {n : ℕ} (W : Fin n → Fin n → ℝ) (i j : Fin n) : ipUpTo 0 W i j = 0 := by
  unfold ipUpTo; simp

lemma tW_lt {n : ℕ} (t : Fin n → Fin n → ℝ) (i k : Fin n) (h : k < i) :
    tW t i k = t i k * rres t i k.val := by
  unfold tW rres
  rw [if_pos h]
  congr 1

lemma ip_mono {n : ℕ} (W : Fin n → Fin n → ℝ) (i : Fin n) (m m' : ℕ) (h : m ≤ m') :
    ipUpTo m W i i ≤ ipUpTo m' W i i := by
  unfold ipUpTo
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h1 : k.val < m
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]; split_ifs <;> nlinarith [mul_self_nonneg (W i k)]

/-- Telescoping: for a row `i ≥ v` whose squared projection is `< 1`, all entries `t i l`, `l < v`,
have `t² < 1` and `‖π_v(w_i)‖² + r_i(v)² = 1`. -/
lemma telescope {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (v : ℕ) (hv : v ≤ i.val)
    (hlt : ipUpTo v (tW t) i i < 1) :
    ∀ m, m ≤ v → (∀ l : Fin n, l.val < m → t i l ^ 2 < 1) ∧
      ipUpTo m (tW t) i i + rres t i m ^ 2 = 1 := by
  intro m
  induction m with
  | zero => intro _; refine ⟨fun l hl => absurd hl (Nat.not_lt_zero _), ?_⟩; rw [ip_zero, rres_zero]; ring
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hmn : m < n := by have := i.isLt; omega
    set l0 : Fin n := ⟨m, hmn⟩ with hl0
    have hl0i : l0 < i := by rw [Fin.lt_iff_val_lt_val]; simp [hl0]; omega
    have hW : tW t i l0 = t i l0 * rres t i m := tW_lt t i l0 hl0i
    have hip := ip_succ (tW t) i i m hmn
    have hres := rres_succ t i m hmn
    have ht : t i l0 ^ 2 < 1 := by
      by_contra hc; push Not at hc
      have : 1 ≤ ipUpTo (m + 1) (tW t) i i := by
        rw [hip, ← hl0, hW]
        nlinarith [sq_nonneg (rres t i m)]
      have := ip_mono (tW t) i (m + 1) v hm
      linarith
    refine ⟨fun l hl => ?_, ?_⟩
    · by_cases hl' : l.val < m
      · exact h1 l hl'
      · have : l = l0 := by ext; simp [hl0]; omega
        rw [this]; exact ht
    · rw [hip, ← hl0, hres, hW, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith

lemma rres_pos {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (v : ℕ)
    (h : ∀ l : Fin n, l.val < v → t i l ^ 2 < 1) : 0 < rres t i v := by
  unfold rres
  refine Finset.prod_pos fun l _ => ?_
  split_ifs with hl
  · exact Real.sqrt_pos.2 (by linarith [h l hl])
  · exact one_pos

end RBFgeo

theorem solution {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (v : ℕ) (hv : v ≤ i.val)
    (hlt : RGGThreshold.ipUpTo v (RGGThreshold.tW t) i i < 1) :
    0 < RGGThreshold.rres t i v ∧ RGGThreshold.rres t i v ^ 2 = 1 - RGGThreshold.ipUpTo v (RGGThreshold.tW t) i i := by
  obtain ⟨h1, h2⟩ := RBFgeo.telescope t i v hv hlt v le_rfl
  exact ⟨RBFgeo.rres_pos t i v h1, by linarith⟩
