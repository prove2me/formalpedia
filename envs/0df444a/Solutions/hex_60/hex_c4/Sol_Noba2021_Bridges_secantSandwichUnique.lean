-- Prove2me | solution 1 for Noba2021.Bridges.secantSandwichUnique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:56:43.212278+00:00
-- url     : https://prove2.me/submissions/53671e25-bed7-44c6-b529-8ad8bd82e032

import Mathlib
open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false

theorem solution (F G f : ℝ → ℝ) (x y : ℝ) (hxy : x ≤ y)
    (hF : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b →
      (b-a)*f a ≤ F b-F a ∧ F b-F a ≤ (b-a)*f b)
    (hG : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b →
      (b-a)*f a ≤ G b-G a ∧ G b-G a ≤ (b-a)*f b) :
    F y-F x = G y-G x := by
  let D := fun z => F z-G z
  have hh (n : ℕ) (hn : 0 < n) :
      |D y-D x| ≤ ((y-x)/(n:ℝ))*(f y-f x) := by
    let r := (y-x)/(n:ℝ)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxy) (Nat.cast_nonneg _)
    let u (k : ℕ) := x+(k:ℝ)*r
    have hu0 : u 0 = x := by simp [u]
    have hun : u n = y := by
      dsimp [u,r]
      have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [h] <;> ring
    have hstep (i : ℕ) : u (i+1)-u i = r := by simp only [u,Nat.cast_succ]; ring
    have hu : Monotone u := fun a b hab =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ (b:ℝ) by exact_mod_cast hab) hr)
    have hpu (i : ℕ) (hi : i ≤ n) : u i ∈ Icc x y :=
      ⟨hu0 ▸ hu (Nat.zero_le i),hun ▸ hu hi⟩
    have hB (i : ℕ) (hi : i ∈ Finset.range n) :
        |D (u (i+1))-D (u i)| ≤ r*(f (u (i+1))-f (u i)) := by
      have htop : u i ≤ u (i+1) := hu (Nat.le_succ i)
      have hi' := Finset.mem_range.mp hi
      have h' := hF _ (hpu i hi'.le) _ (hpu (i+1) hi') htop
      have h'' := hG _ (hpu i hi'.le) _ (hpu (i+1) hi') htop
      rw [hstep] at h' h''
      apply abs_le.mpr
      dsimp [D]
      constructor <;> linarith [h'.1,h'.2,h''.1,h''.2]
    calc
      _ = |∑ i ∈ Finset.range n, (D (u (i+1))-D (u i))| := by
        rw [Finset.sum_range_sub (fun k => D (u k)) n,hu0,hun]
      _ ≤ ∑ i ∈ Finset.range n, |D (u (i+1))-D (u i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, r*(f (u (i+1))-f (u i)) := Finset.sum_le_sum hB
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_range_sub (fun k => f (u k)) n,hu0,hun]
  have hlim : Tendsto (fun n : ℕ => ((y-x)/(n:ℝ))*(f y-f x)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero,zero_mul] using (hi.const_mul (y-x)).mul_const (f y-f x)
  have he : |D y-D x| ≤ 0 := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hh)
  have h := abs_nonpos_iff.mp he
  dsimp [D] at h
  linarith
