-- Prove2me | solution 1 for Noba2021.Bridges.uniformTimeGridCell
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:30:36.713615+00:00
-- url     : https://prove2.me/submissions/e1806e96-1212-4fa8-9f3e-dd7b52206937

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (T s : ℝ) (hT : 0 < T) (hs : s∈Ioc (0:ℝ) T) (n : ℕ) :
    let δ := T/((n:ℝ)+1)
    let k := ⌈s/δ⌉₊ - 1
    k < n+1 ∧ s∈Ioc ((k:ℝ)*δ) (((k:ℝ)+1)*δ) ∧
    ∀ j < n+1, s∈Ioc ((j:ℝ)*δ) (((j:ℝ)+1)*δ) → j=k := by
  dsimp only
  let δ := T/((n:ℝ)+1)
  let m := ⌈s/δ⌉₊
  let k := m-1
  have hd : 0 < δ := div_pos hT (by positivity)
  have hsp : 0 < s := hs.1
  have hu : 0 < s/δ := div_pos hsp hd
  have hm : 0 < m := by
    have H := Nat.le_ceil (s/δ)
    by_contra! h
    have he : m=0 := Nat.eq_zero_of_le_zero h
    change s/δ≤(m:ℝ) at H
    rw [he,Nat.cast_zero] at H
    linarith
  have hM : m ≤ n+1 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hd).mpr
    have H : ((n+1:ℕ):ℝ)*δ=T := by
      push_cast
      unfold δ
      field_simp [show (n:ℝ)+1≠0 by positivity]
    rw [H]
    exact hs.2
  have hk : k+1=m := Nat.sub_add_cancel hm
  have hkM : (k:ℝ)+1=(m:ℝ) := by exact_mod_cast hk
  have hsk : ((k:ℝ)*δ) < s := by
    apply (lt_div_iff₀ hd).mp
    have H := Nat.ceil_lt_add_one hu.le
    change (m:ℝ) < s/δ+1 at H
    linarith
  have hsM : s ≤ ((k:ℝ)+1)*δ := by
    apply (div_le_iff₀ hd).mp
    rw [hkM]
    exact Nat.le_ceil _
  change k < n+1 ∧ s∈Ioc ((k:ℝ)*δ) (((k:ℝ)+1)*δ) ∧ _
  refine ⟨by omega,⟨hsk,hsM⟩,?_⟩
  intro j hj hjs
  rcases lt_trichotomy j k with h|h|h
  · have H : (j:ℝ)+1≤k := by exact_mod_cast h
    exact (hsk.not_ge (hjs.2.trans (mul_le_mul_of_nonneg_right H hd.le))).elim
  · exact h
  · have H : (k:ℝ)+1≤j := by exact_mod_cast h
    exact (hjs.1.not_ge (hsM.trans (mul_le_mul_of_nonneg_right H hd.le))).elim
