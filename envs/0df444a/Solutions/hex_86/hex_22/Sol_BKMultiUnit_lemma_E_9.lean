-- Prove2me | solution 1 for BKMultiUnit.lemma_E_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:53:18.318558+00:00
-- url     : https://prove2.me/submissions/1ace3cf5-8628-454a-be04-33e25d7ffbe6

import Definitions.hex_26.hex_d3.Def_BKMultiUnit_orderStatDensity

open BKMultiUnit Set

theorem solution (m n k s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) (hmn : m ≤ n) (Γ : ℝ)
    (hΓ : Γ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ qd ∈ Set.Icc (0 : ℝ) 1,
      (∀ q ∈ Set.Icc 0 qd,
        Γ * n * orderStatDensity m (n - 1) q ≤ ((n + k : ℕ) : ℝ) * orderStatDensity s (n + k - 1) q) ∧
      (∀ q ∈ Set.Icc qd 1,
        (q = 1 → ¬ (k = 0 ∧ n = s + 1 ∧ (m = n ∨ Γ < 1)) ∧ ¬ (k = 1 ∧ n = s)) →
        ((n + k : ℕ) : ℝ) * orderStatDensity s (n + k - 1) q ≤ Γ * n * orderStatDensity m (n - 1) q) := by
  let A : ℝ := (n+k : ℕ) * ((n+k-1 : ℕ) : ℝ) * ((n+k-1-1).choose (s-1) : ℝ)
  let B : ℝ := Γ * n * ((n-1 : ℕ) : ℝ) * ((n-1-1).choose (m-1) : ℝ)
  let a := n+k-1-s - (n-1-m)
  let b := m-s
  let f (q : ℝ) := A * (1-q)^a - B*q^b
  let g (q : ℝ) := (1-q)^(n-1-m) * q^(s-1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; have := hΓ.1; positivity
  have hg {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : 0 ≤ g q :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hq.2) _) (pow_nonneg hq.1 _)
  have ident (q : ℝ) :
      ((n+k : ℕ) : ℝ) * orderStatDensity s (n+k-1) q -
      Γ*n*orderStatDensity m (n-1) q = g q * f q := by
    have e : n+k-1-s = (n-1-m)+a := by dsimp [a]; omega
    have e' : m-1 = (s-1)+b := by dsimp [b]; omega
    simp only [orderStatDensity,g,f,A,B]
    rw [show (1-q)^(n+k-1-s) = _ from congrArg (fun z : ℕ => (1-q)^z) e,
        show q^(m-1) = _ from congrArg (fun z : ℕ => q^z) e',pow_add,pow_add]
    ring
  have anti : AntitoneOn f (Icc 0 1) := by
    intro x hx y hy h
    exact sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (by linarith) _) hA)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 h _) hB)
  have start : 0 ≤ f 0 := by
    by_cases he : s = m
    · subst m
      simp [f,b]
      have hc := Nat.choose_le_choose (s-1) (show n-1-1 ≤ n+k-1-1 by omega)
      have h1 := hΓ.2
      dsimp [A,B]
      gcongr
      · calc Γ * (n : ℝ) ≤ 1*n := by gcongr
             _ ≤ ((n+k : ℕ) : ℝ) := by simp
      · omega
    · have hb : b ≠ 0 := by dsimp [b]; omega
      simpa [f,hb] using hA
  by_cases last : f 1 ≤ 0
  · have cont : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨d,hd,he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) cont.continuousOn
      (show 0 ∈ Icc (f 1) (f 0) from ⟨last,start⟩)
    refine ⟨d,hd,?_,?_⟩
    · intro q hq
      have hi : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.trans hd.2⟩
      apply sub_nonneg.mp
      rw [ident]
      exact mul_nonneg (hg hi) (by simpa [he] using anti hi hd hq.2)
    · intro q hq _
      have hi : q ∈ Icc (0:ℝ) 1 := ⟨hd.1.trans hq.1,hq.2⟩
      apply sub_nonpos.mp
      rw [ident]
      apply mul_nonpos_of_nonneg_of_nonpos (hg hi)
      simpa [he] using anti hd hi hq.1
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_,?_⟩
    · intro q hq
      apply sub_nonneg.mp
      rw [ident]
      exact mul_nonneg (hg hq) ((le_of_not_ge last).trans (anti hq ⟨zero_le_one,le_rfl⟩ hq.2))
    · intro q hq h
      obtain rfl : q = 1 := le_antisymm hq.2 hq.1
      specialize h rfl
      by_cases ha : n+k-1-s = 0
      · by_cases hnn : n+k-1 < s
        · have : k = 0 := by omega
          subst k
          have : m = s := by omega
          subst m
          have : n = s := by omega
          subst n
          by_cases hh : s = 1
          · subst s; norm_num [orderStatDensity]
          · have hc : (s-1-1).choose (s-1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [orderStatDensity,hc]
        · have hks : k = 0 := by by_contra hh; exact h.2 ⟨by omega,by omega⟩
          subst k
          have hG : Γ = 1 := by
            apply le_antisymm hΓ.2
            by_contra! hh
            exact h.1 ⟨rfl,by omega,Or.inr hh⟩
          have hms : m = s := by
            by_contra hh
            exact h.1 ⟨rfl,by omega,Or.inl (by omega)⟩
          simp [hG,hms]
      · simp [orderStatDensity,ha]
        have := hΓ.1
        positivity
