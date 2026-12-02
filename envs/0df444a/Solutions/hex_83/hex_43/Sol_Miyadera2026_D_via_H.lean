-- Prove2me | solution 1 for Miyadera2026.D_via_H
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-02T16:54:26.186037+00:00
-- url     : https://prove2.me/submissions/ec75280d-03f8-4b05-9cdd-1db391e2286e

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs

namespace Miyadera2026
open Finset Matrix

lemma sgn_eq (b : Bool) : sgn b = 1 - 2 * (if b then 0 else 1) := by
  cases b <;> simp [sgn]

lemma surplus_eq {n : ℕ} (ε : Fin n → Bool) :
    surplus ε = n - 2 * ∑ j, (if ε j then (0:ℤ) else 1) := by
  unfold surplus; simp_rw [sgn_eq]; rw [sum_sub_distrib, ← mul_sum]; simp

lemma surplus_bounds {n : ℕ} (ε : Fin n → Bool) :
    -(n:ℤ) ≤ surplus ε ∧ surplus ε ≤ n := by
  have h0 : 0 ≤ ∑ j, (if ε j then (0:ℤ) else 1) :=
    sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  have h1 : ∑ j, (if ε j then (0:ℤ) else 1) ≤ n := by
    calc _ ≤ ∑ j : Fin n, (1:ℤ) := sum_le_sum (fun j _ => by split_ifs <;> norm_num)
      _ = n := by simp
  rw [surplus_eq]; constructor <;> omega

lemma surplus_par {n : ℕ} (ε : Fin n → Bool) : ∃ c : ℤ, surplus ε = n - 2 * c :=
  ⟨_, surplus_eq ε⟩

lemma gcoef_zero {n : ℕ} {i : Fin n} {k : ℤ}
    (hk : k < -(n:ℤ) ∨ (n:ℤ) < k ∨ ¬ (2 ∣ (k - n))) : gcoef n i k = 0 := by
  unfold gcoef
  apply Finset.sum_eq_zero
  intro ε hε
  exfalso
  obtain ⟨_, hs⟩ := mem_filter.1 hε
  have := surplus_bounds ε
  obtain ⟨c, hc⟩ := surplus_par ε
  omega

lemma fiber {R : Type*} [CommRing R] (n : ℕ) (i : Fin n) (f : ℤ → R) :
    ∑ ε ∈ adm n, f (surplus ε) * (sgn (ε i) : R)
      = ∑ k ∈ Icc (-(n:ℤ)) n, f k * (gcoef n i k : R) := by
  have hm : ∀ ε ∈ adm n, surplus ε ∈ Icc (-(n:ℤ)) n := by
    intro ε _; rw [mem_Icc]; exact surplus_bounds ε
  rw [← sum_fiberwise_of_maps_to (g := surplus) hm]
  apply sum_congr rfl; intro k hk
  unfold gcoef; push_cast; rw [mul_sum]
  apply sum_congr rfl; intro ε hε; rw [(mem_filter.1 hε).2]

lemma h_zero {n : ℕ} {i : Fin n} {h : ℤ → ℤ} (hh : IsH n i h) (m : ℤ)
    (hm : (n:ℤ) ≤ m ∨ 2 ∣ (m - n)) : h m = 0 := by
  obtain ⟨⟨N, hN⟩, -, hg⟩ := hh
  have step : ∀ t : ℕ, h m = h (m + 2 * t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hg (m + 2 * t + 1)
      rw [gcoef_zero (by omega)] at h1
      have e1 : m + 2 * (t:ℤ) + 1 - 1 = m + 2 * t := by ring
      have e2 : m + 2 * ((t + 1 : ℕ) : ℤ) = m + 2 * t + 1 + 1 := by push_cast; ring
      rw [e1] at h1
      rw [e2, ih]; linarith
  rw [step (N + 1 + m.natAbs)]
  apply hN
  rw [lt_abs]; left; omega

lemma h_zero' {n : ℕ} {i : Fin n} {h : ℤ → ℤ} (hh : IsH n i h) (m : ℤ)
    (hm : (n:ℤ) ≤ m ∨ m ≤ -(n:ℤ)) : h m = 0 := by
  rcases hm with hm | hm
  · exact h_zero hh m (Or.inl hm)
  · rw [← hh.2.1 m]; exact h_zero hh (-m) (Or.inl (by omega))

lemma conv_sum {M : Type*} [AddCommMonoid M] (G : ℤ → M) (n : ℕ) :
    ∑ k ∈ Icc (1:ℤ) n, G k = ∑ j ∈ range n, G ((j:ℤ) + 1) := by
  symm
  apply sum_nbij' (fun j : ℕ => (j:ℤ) + 1) (fun k : ℤ => (k - 1).toNat)
  · intro x hx; simp only [mem_Icc, mem_range] at *; omega
  · intro x hx; simp only [mem_Icc, mem_range] at *; omega
  · intro x hx; simp only [mem_Icc, mem_range] at *; omega
  · intro x hx; simp only [mem_Icc, mem_range] at *; omega
  · intro x hx; rfl

lemma tel (H : ℤ → ℤ) (n : ℕ) :
    ∑ j ∈ range n, (H j - H ((j:ℤ) + 2)) = H 0 + H 1 - H n - H ((n:ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]; push_cast
    have : (m:ℤ) + 1 + 1 = m + 2 := by ring
    rw [this]; ring

lemma ind (w : ℕ → ℝ) (h : ℤ → ℤ) (m : ℕ) :
    ∑ j ∈ range m, w (((j:ℤ)+1).toNat) * ((h ((j:ℤ)+1-1) : ℝ) - h ((j:ℤ)+1+1))
      = ∑ k ∈ range m, (h k : ℝ) * (w (k+1) - if 2 ≤ k then w (k-1) else 0)
        - (if 2 ≤ m then (h m : ℝ) * w (m-1) else 0)
        - (if 1 ≤ m then (h ((m:ℤ)+1) : ℝ) * w m else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have e1 : ((m:ℤ)+1).toNat = m+1 := by omega
    have e2 : (m:ℤ)+1-1 = m := by ring
    rw [e1, e2]
    push_cast
    rcases m with _ | _ | m
    · simp; try ring
    · simp; try ring
    · simp; try ring

lemma sum_shift (F : ℤ → ℤ) (a b c : ℤ) :
    ∑ k ∈ Icc a b, F k = ∑ j ∈ Icc (a + c) (b + c), F (j - c) := by
  apply sum_nbij' (fun k => k + c) (fun j => j - c)
  · intro x hx; simp only [mem_Icc] at *; omega
  · intro x hx; simp only [mem_Icc] at *; omega
  · intro x _; simp
  · intro x _; simp
  · intro x _; simp

theorem D_via_H (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) :
    (∀ w : ℕ → ℝ, Dw w n i = ∑ k ∈ range (n + 1), (h k : ℝ) *
      (w (k + 1) - if 2 ≤ k then w (k - 1) else 0)) ∧
    D n i = h (if n % 2 = 0 then 1 else 0) ∧
    W n i = 2 * ∑ k ∈ Icc (-(n : ℤ)) n, h k := by
  have hg : ∀ k, gcoef n i k = h (k - 1) - h (k + 1) := hh.2.2
  have hn : h n = 0 := h_zero hh n (Or.inl le_rfl)
  have hn1 : h ((n:ℤ) + 1) = 0 := h_zero hh _ (Or.inl (by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have hD : Dw w n i = ∑ ε ∈ adm n,
        (if 0 < surplus ε then w (surplus ε).toNat else 0) * (sgn (ε i) : ℝ) := by
      unfold Dw keys; rw [sum_filter]; apply sum_congr rfl; intro ε _; split_ifs <;> simp
    rw [hD]
    refine (fiber n i (fun k : ℤ => if 0 < k then w k.toNat else 0)).trans ?_
    have s1 : ∑ k ∈ Icc (-(n:ℤ)) n, (if 0 < k then w k.toNat else 0) * (gcoef n i k : ℝ)
        = ∑ k ∈ (Icc (-(n:ℤ)) n).filter (fun k => 0 < k),
            w k.toNat * ((h (k-1) : ℝ) - h (k+1)) := by
      rw [sum_filter]; apply sum_congr rfl; intro k _
      split_ifs <;> simp [hg k]
    have s2 : (Icc (-(n:ℤ)) n).filter (fun k => 0 < k) = Icc (1:ℤ) n := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [s1, s2, conv_sum (fun k : ℤ => w k.toNat * ((h (k-1) : ℝ) - h (k+1))) n]
    rw [ind w h n, sum_range_succ, hn, hn1]
    simp
  · have hD : D n i = ∑ ε ∈ adm n, (if 0 < surplus ε then (1:ℤ) else 0) * (Int.cast (sgn (ε i)) : ℤ) := by
      unfold D keys; rw [sum_filter]; apply sum_congr rfl; intro ε _; split_ifs <;> simp
    rw [hD]
    refine (fiber n i (fun k : ℤ => if 0 < k then (1:ℤ) else 0)).trans ?_
    have s1 : ∑ k ∈ Icc (-(n:ℤ)) n, (if 0 < k then (1:ℤ) else 0) * (Int.cast (gcoef n i k) : ℤ)
        = ∑ k ∈ (Icc (-(n:ℤ)) n).filter (fun k => 0 < k), (h (k-1) - h (k+1)) := by
      rw [sum_filter]; apply sum_congr rfl; intro k _
      split_ifs <;> simp [hg k]
    have s2 : (Icc (-(n:ℤ)) n).filter (fun k => 0 < k) = Icc (1:ℤ) n := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [s1, s2, conv_sum (fun k : ℤ => (h (k-1) - h (k+1))) n]
    have e : ∀ j : ℕ, h ((j:ℤ)+1-1) - h ((j:ℤ)+1+1) = h j - h ((j:ℤ)+2) := by
      intro j; congr 2 <;> ring
    simp_rw [e]
    rw [tel h n, hn, hn1]
    by_cases hp : n % 2 = 0
    · have : h 0 = 0 := h_zero hh 0 (Or.inr (by omega))
      simp [hp, this]
    · have : h 1 = 0 := h_zero hh 1 (Or.inr (by omega))
      simp [hp, this]
  · have hW : W n i = ∑ ε ∈ adm n, (fun k : ℤ => k) (surplus ε) * (Int.cast (sgn (ε i)) : ℤ) := by simp [W]
    rw [hW, fiber n i (fun k : ℤ => k)]
    simp only [Int.cast_id, hg, mul_sub]
    rw [sum_sub_distrib]
    have hz : ∀ j : ℤ, j ∉ Icc (-(n:ℤ)+1) ((n:ℤ)-1) → h j = 0 := by
      intro j hj; rw [mem_Icc] at hj; apply h_zero' hh; omega
    have A : ∑ k ∈ Icc (-(n:ℤ)) n, k * h (k - 1)
        = ∑ j ∈ Icc (-((n:ℤ)+1)) (n+1), (j + 1) * h j := by
      rw [sum_shift (fun k => k * h (k - 1)) (-(n:ℤ)) n (-1)]
      simp only [sub_neg_eq_add, add_sub_cancel_right]
      apply sum_subset
      · intro x; simp only [mem_Icc]; omega
      · intro x _ hx
        have : h x = 0 := hz x (by simp only [mem_Icc] at *; omega)
        simp [this]
    have B : ∑ k ∈ Icc (-(n:ℤ)) n, k * h (k + 1)
        = ∑ j ∈ Icc (-((n:ℤ)+1)) (n+1), (j - 1) * h j := by
      rw [sum_shift (fun k => k * h (k + 1)) (-(n:ℤ)) n 1]
      simp only [sub_add_cancel]
      apply sum_subset
      · intro x; simp only [mem_Icc]; omega
      · intro x _ hx
        have : h x = 0 := hz x (by simp only [mem_Icc] at *; omega)
        simp [this]
    rw [A, B, ← sum_sub_distrib]
    have C : ∑ j ∈ Icc (-((n:ℤ)+1)) (n+1), ((j + 1) * h j - (j - 1) * h j)
        = ∑ j ∈ Icc (-((n:ℤ)+1)) (n+1), 2 * h j := by
      apply sum_congr rfl; intro j _; ring
    rw [C, ← mul_sum]
    congr 1
    symm
    apply sum_subset
    · intro x; simp only [mem_Icc]; omega
    · intro x _ hx
      exact hz x (by simp only [mem_Icc] at *; omega)

end Miyadera2026


-- Platform entry point: restates the target verbatim.
namespace Miyadera2026
open Finset Matrix

theorem _root_.solution (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) :
    (∀ w : ℕ → ℝ, Dw w n i = ∑ k ∈ range (n + 1), (h k : ℝ) *
      (w (k + 1) - if 2 ≤ k then w (k - 1) else 0)) ∧
    D n i = h (if n % 2 = 0 then 1 else 0) ∧
    W n i = 2 * ∑ k ∈ Icc (-(n : ℤ)) n, h k := by
  apply @Miyadera2026.D_via_H <;> assumption

end Miyadera2026
