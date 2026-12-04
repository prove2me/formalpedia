-- Prove2me | solution 1 for LocalDOvS.SUS.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:57:10.905028+00:00
-- url     : https://prove2.me/submissions/6601f3a1-2fe2-44f4-ae3e-badbc1dbddcb

import Mathlib
import Definitions.hex_d2.hex_59.Def_LocalDOvS_SUS_DiscConvex
import Definitions.hex_16.hex_3d.Def_LocalDOvS_SUS_interp

open LocalDOvS.SUS

/-- The affine piece of `interp f` on `[k, k + 1]`. -/
noncomputable def lineK (f : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (f (k + 1) - f k) * (x - k) + f k

lemma lineK_succ_sub (f : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    lineK f (k + 1) x - lineK f k x =
      (f (k + 2) - 2 * f (k + 1) + f k) * (x - (k + 1 : ℕ)) := by
  simp only [lineK]; push_cast; ring

lemma slope_mono {N : ℕ} {f : ℕ → ℝ} (hf : DiscConvex N f) {k : ℕ} (hk : 1 ≤ k)
    (hkN : k + 2 ≤ N) : 0 ≤ f (k + 2) - 2 * f (k + 1) + f k := by
  have := hf (k + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at this
  have e : k + 1 + 1 = k + 2 := rfl
  rw [e] at this; linarith

lemma lineK_up {N : ℕ} {f : ℕ → ℝ} (hf : DiscConvex N f) {j : ℕ} (hj : 1 ≤ j)
    {x : ℝ} : ∀ m, j ≤ m → m + 1 ≤ N → (m : ℝ) ≤ x → lineK f j x ≤ lineK f m x := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intros; exact le_rfl
  | succ m hjm ih =>
    intro hN hx
    have h1 := ih (by omega) (by push_cast at hx ⊢; linarith)
    have h2 := lineK_succ_sub f m x
    have h3 := slope_mono hf (k := m) (by omega) (by omega)
    have h4 : (0 : ℝ) ≤ x - (m + 1 : ℕ) := by linarith
    nlinarith [mul_nonneg h3 h4]

lemma lineK_down {N : ℕ} {f : ℕ → ℝ} (hf : DiscConvex N f) {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ≤ (m : ℝ) + 1) : ∀ k, m ≤ k → k + 1 ≤ N → lineK f k x ≤ lineK f m x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intros; exact le_rfl
  | succ k hmk ih =>
    intro hN
    have h1 := ih (by omega)
    have h2 := lineK_succ_sub f k x
    have h3 := slope_mono hf (k := k) (by omega) (by omega)
    have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have h4 : x - (k + 1 : ℕ) ≤ 0 := by push_cast; linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3 h4]

/-- On `[1, N]`, `interp f` equals the piece of index `min ⌊x⌋₊ (N - 1)`. -/
lemma interp_piece {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) {x : ℝ} (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    ∃ m : ℕ, 1 ≤ m ∧ m + 1 ≤ N ∧ (m : ℝ) ≤ x ∧ x ≤ m + 1 ∧
      LocalDOvS.SUS.interp f x = lineK f m x := by
  have h0 : (0 : ℝ) ≤ x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  by_cases hlt : x < N
  · have hflN : ⌊x⌋₊ < N := (Nat.floor_lt h0).2 hlt
    refine ⟨⌊x⌋₊, hfl1, by omega, Nat.floor_le h0, (Nat.lt_floor_add_one x).le, rfl⟩
  · have hx : x = N := le_antisymm hxN (not_lt.1 hlt)
    subst hx
    refine ⟨N - 1, by omega, by omega, ?_, ?_, ?_⟩
    · have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; linarith
    · have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; linarith
    · have e : N - 1 + 1 = N := by omega
      have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [LocalDOvS.SUS.interp, lineK, Nat.floor_natCast, sub_self, mul_zero, zero_add,
        e, this]
      ring

theorem solution (N : ℕ) (hN : 2 ≤ N) (f : ℕ → ℝ) (hf : LocalDOvS.SUS.DiscConvex N f) :
    (∀ x₀ ∈ Finset.Icc 1 (N - 1), ∀ x ∈ Set.Icc (x₀ : ℝ) (x₀ + 1),
      LocalDOvS.SUS.interp f x = (f (x₀ + 1) - f x₀) * (x - x₀) + f x₀) ∧
    (∀ n ∈ Finset.Icc 1 N, LocalDOvS.SUS.interp f n = f n) ∧
    ConvexOn ℝ (Set.Icc (1 : ℝ) N) (LocalDOvS.SUS.interp f) ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N →
      ∀ x ∈ Set.Icc (a : ℝ) b, ∃ n ∈ Finset.Icc a b, f n ≤ LocalDOvS.SUS.interp f x) := by
  have hnat : ∀ n : ℕ, LocalDOvS.SUS.interp f n = f n := by
    intro n; simp [LocalDOvS.SUS.interp]
  refine ⟨?_, fun n _ => hnat n, ?_, ?_⟩
  · intro x₀ _ x hx
    obtain ⟨hx1, hx2⟩ := hx
    have h0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg _) hx1
    rcases hx2.lt_or_eq with hlt | heq
    · have hfl : ⌊x⌋₊ = x₀ := by
        rw [Nat.floor_eq_iff h0]; exact ⟨hx1, hlt⟩
      simp only [LocalDOvS.SUS.interp, hfl]
    · subst heq
      have := hnat (x₀ + 1); push_cast at this
      rw [this]; ring
  · refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ Set.Icc (1 : ℝ) N := (convex_Icc _ _) hx hy ha hb hab
    obtain ⟨m, hm1, hmN, hmz, hzm, hz_eq⟩ := interp_piece hN f hz.1 hz.2
    have bound : ∀ w ∈ Set.Icc (1 : ℝ) N, lineK f m w ≤ LocalDOvS.SUS.interp f w := by
      intro w hw
      obtain ⟨k, hk1, hkN, hkw, hwk, hw_eq⟩ := interp_piece hN f hw.1 hw.2
      rw [hw_eq]
      rcases le_total m k with h | h
      · exact lineK_up hf hm1 k h hkN hkw
      · exact lineK_down hf hk1 hwk m h hmN
    have hlin : lineK f m (a • x + b • y) = a * lineK f m x + b * lineK f m y := by
      simp only [lineK, smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this; ring
    simp only [smul_eq_mul] at hz_eq ⊢
    rw [hz_eq]
    simp only [smul_eq_mul] at hlin
    rw [hlin]
    have := bound x hx; have := bound y hy
    nlinarith
  · intro a b ha hab hbN x hx
    obtain ⟨hxa, hxb⟩ := hx
    rcases hxb.lt_or_eq with hlt | heq
    · have h0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg _) hxa
      have hm1 : a ≤ ⌊x⌋₊ := Nat.le_floor hxa
      have hm2 : ⌊x⌋₊ < b := (Nat.floor_lt h0).2 hlt
      have hfl := Nat.floor_le h0
      have hfl' := (Nat.lt_floor_add_one x).le
      rcases le_total (f ⌊x⌋₊) (f (⌊x⌋₊ + 1)) with h | h
      · refine ⟨⌊x⌋₊, Finset.mem_Icc.2 ⟨hm1, hm2.le⟩, ?_⟩
        simp only [LocalDOvS.SUS.interp]
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hfl)]
      · refine ⟨⌊x⌋₊ + 1, Finset.mem_Icc.2 ⟨by omega, hm2⟩, ?_⟩
        simp only [LocalDOvS.SUS.interp]
        have : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 - x := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 h) this]
    · refine ⟨b, Finset.mem_Icc.2 ⟨hab, le_rfl⟩, ?_⟩
      rw [heq, hnat]
