-- Prove2me | solution 1 for WarrantyMatch.lemma_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T22:10:10.748921+00:00
-- url     : https://prove2.me/submissions/cff403c5-6cb2-4813-8bf5-f74616dacaa4

import Mathlib

open Finset

private lemma f_le_linear {m : ℕ} (hm : 2 ≤ m) {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hf0 : ∀ x ≤ 0, f x = 0)
    {i j : ℕ} (hi : i ∈ Icc 1 m) (hj : j ∈ Icc 1 m) :
    f ((j : ℝ) - i) ≤ max ((j : ℝ) - i) 0 / ((m : ℝ) - 1) * f ((m : ℝ) - 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  by_cases hji : j ≤ i
  · have hle : (j : ℝ) - i ≤ 0 := by
      have : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
      linarith
    rw [hf0 _ hle, max_eq_right hle]
    simp
  · push Not at hji
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hjm : j ≤ m := (mem_Icc.mp hj).2
    have hpos : (0 : ℝ) < (j : ℝ) - i := by
      have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hji
      linarith
    have hle_m : (j : ℝ) - i ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      linarith
    rw [max_eq_left hpos.le]
    set t : ℝ := ((j : ℝ) - i) / ((m : ℝ) - 1)
    have ht0 : 0 ≤ t := div_nonneg hpos.le hm1.le
    have ht1 : t ≤ 1 := (div_le_one hm1).mpr hle_m
    have hcomb : (1 - t) • (0 : ℝ) + t • ((m : ℝ) - 1) = (j : ℝ) - i := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]
      exact div_mul_cancel₀ _ hm1.ne'
    have hcv := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((m : ℝ) - 1))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hcomb, hf0 0 le_rfl] at hcv
    simpa [smul_eq_mul, t] using hcv

private lemma max_sub_eq_sum_indicator {m : ℕ} {i j : ℕ}
    (hi : i ∈ Icc 1 m) (hj : j ∈ Icc 1 m) :
    max ((j : ℝ) - i) 0 =
      ∑ k ∈ Icc 1 (m - 1), if i ≤ k ∧ k < j then (1 : ℝ) else 0 := by
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  have hjm : j ≤ m := (mem_Icc.mp hj).2
  by_cases hji : j ≤ i
  · have hle : (j : ℝ) - i ≤ 0 := by
      have : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
      linarith
    rw [max_eq_right hle]
    symm
    apply sum_eq_zero
    intro k _
    have : ¬(i ≤ k ∧ k < j) := by omega
    simp [this]
  · push Not at hji
    have hpos : (0 : ℝ) ≤ (j : ℝ) - i := by
      have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hji.le
      linarith
    rw [max_eq_left hpos, sum_boole]
    have hfilt : (Icc 1 (m - 1)).filter (fun k => i ≤ k ∧ k < j) = Ico i j := by
      ext k
      simp only [mem_filter, mem_Icc, mem_Ico]
      omega
    rw [hfilt, Nat.card_Ico, Nat.cast_sub hji.le]

theorem solution (m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hmono : Monotone f) (hf0 : ∀ x ≤ 0, f x = 0) :
    (∀ (ε : ℝ) (p q : ℕ → ℝ), (∀ i ∈ Icc 1 m, 0 ≤ p i) → (∀ i ∈ Icc 1 m, 0 ≤ q i) →
        ∑ i ∈ Icc 1 m, p i = 1 → ∑ i ∈ Icc 1 m, q i = 1 →
        (∀ k ∈ Icc 1 m, |∑ i ∈ Icc 1 k, p i - ∑ i ∈ Icc 1 k, q i| ≤ ε) →
        ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * f ((j : ℝ) - i) ≤
          (1 + ε) ^ 2 / 4 * f ((m : ℝ) - 1)) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∃ p q : ℕ → ℝ,
        (∀ i ∈ Icc 1 m, 0 ≤ p i) ∧ (∀ i ∈ Icc 1 m, 0 ≤ q i) ∧
        ∑ i ∈ Icc 1 m, p i = 1 ∧ ∑ i ∈ Icc 1 m, q i = 1 ∧
        (∀ k ∈ Icc 1 m, |∑ i ∈ Icc 1 k, p i - ∑ i ∈ Icc 1 k, q i| ≤ ε) ∧
        ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * f ((j : ℝ) - i) =
          (1 + ε) ^ 2 / 4 * f ((m : ℝ) - 1)) := by
  by_cases hm1 : m = 1
  · subst hm1
    constructor
    · intro ε p q _ _ _ _ _
      simp [hf0 0 le_rfl]
    · intro ε hε0 _
      refine ⟨fun i => if i = 1 then 1 else 0, fun i => if i = 1 then 1 else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i _; dsimp; split_ifs <;> linarith
      · intro i _; dsimp; split_ifs <;> linarith
      · simp
      · simp
      · intro k hk
        have hk1 : k = 1 := by
          have := mem_Icc.mp hk
          omega
        subst hk1
        simpa using hε0
      · simp [hf0 0 le_rfl]
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hfm_nonneg : 0 ≤ f ((m : ℝ) - 1) := by
      rw [← hf0 0 le_rfl]
      exact hmono hm_pos.le
    constructor
    · -- Part 1: Upper bound
      intro ε p q hp hq hpsum hqsum hks
      -- Step 1: Bound f(j - i) linearly by max(j - i, 0) / (m - 1) * f(m - 1)
      have hstep1 :
          ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * f ((j : ℝ) - i) ≤
            (f ((m : ℝ) - 1) / ((m : ℝ) - 1)) *
              ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * max ((j : ℝ) - i) 0 := by
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        have hqp : 0 ≤ q i * p j := mul_nonneg (hq i hi) (hp j hj)
        have hlin := f_le_linear hm2 hconv hf0 hi hj
        have hmul := mul_le_mul_of_nonneg_left hlin hqp
        linarith [show q i * p j * (max ((j : ℝ) - i) 0 / ((m : ℝ) - 1) * f ((m : ℝ) - 1)) =
            f ((m : ℝ) - 1) / ((m : ℝ) - 1) * (q i * p j * max ((j : ℝ) - i) 0) by ring]
      -- Step 2: Rewrite the double sum as ∑_{k=1}^{m-1} Q_k * (1 - P_k)
      have hstep2 :
          ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * max ((j : ℝ) - i) 0 =
            ∑ k ∈ Icc 1 (m - 1), (∑ i ∈ Icc 1 k, q i) * (1 - ∑ j ∈ Icc 1 k, p j) := by
        have h1 :
            ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * max ((j : ℝ) - i) 0 =
              ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m,
                ∑ k ∈ Icc 1 (m - 1), if i ≤ k ∧ k < j then q i * p j else 0 := by
          apply sum_congr rfl
          intro j hj
          apply sum_congr rfl
          intro i hi
          rw [max_sub_eq_sum_indicator hi hj, mul_sum]
          apply sum_congr rfl
          intro k _
          split_ifs <;> ring
        rw [h1]
        -- Swap k to the outermost sum
        trans (∑ k ∈ Icc 1 (m - 1), ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m,
            if i ≤ k ∧ k < j then q i * p j else 0)
        · have hswap1 : ∀ j ∈ Icc 1 m,
              (∑ i ∈ Icc 1 m, ∑ k ∈ Icc 1 (m - 1), if i ≤ k ∧ k < j then q i * p j else 0) =
                ∑ k ∈ Icc 1 (m - 1), ∑ i ∈ Icc 1 m, if i ≤ k ∧ k < j then q i * p j else 0 :=
            fun _ _ => sum_comm
          rw [sum_congr rfl hswap1, sum_comm]
        · apply sum_congr rfl
          intro k hk
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          have hkm : k ≤ m - 1 := (mem_Icc.mp hk).2
          have hinner : ∀ j ∈ Icc 1 m,
              (∑ i ∈ Icc 1 m, if i ≤ k ∧ k < j then q i * p j else 0) =
                if k < j then (∑ i ∈ Icc 1 k, q i) * p j else 0 := by
            intro j _
            by_cases hkj : k < j
            · simp only [hkj, and_true, ↓reduceIte, sum_mul]
              rw [← sum_filter]
              congr 1
              ext i
              simp only [mem_filter, mem_Icc]
              omega
            · simp [hkj]
          rw [sum_congr rfl hinner, ← sum_filter, ← mul_sum]
          congr 1
          have hsplit : (Icc 1 m).filter (fun j => k < j) = Icc (k + 1) m := by
            ext j
            simp only [mem_filter, mem_Icc]
            omega
          rw [hsplit]
          have hunion : Icc 1 m = Icc 1 k ∪ Icc (k + 1) m := by
            ext j
            simp only [mem_Icc, mem_union]
            omega
          have hdisj : Disjoint (Icc 1 k) (Icc (k + 1) m) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [mem_Icc] at hj1 hj2
            omega
          have hsum_eq : ∑ j ∈ Icc 1 m, p j =
              (∑ j ∈ Icc 1 k, p j) + ∑ j ∈ Icc (k + 1) m, p j := by
            rw [hunion, sum_union hdisj]
          linarith
      -- Step 3: Bound each term Q_k * (1 - P_k) ≤ (1 + ε)^2 / 4
      have hstep3 :
          ∑ k ∈ Icc 1 (m - 1), (∑ i ∈ Icc 1 k, q i) * (1 - ∑ j ∈ Icc 1 k, p j) ≤
            ((m : ℝ) - 1) * ((1 + ε) ^ 2 / 4) := by
        have hterm : ∀ k ∈ Icc 1 (m - 1),
            (∑ i ∈ Icc 1 k, q i) * (1 - ∑ j ∈ Icc 1 k, p j) ≤ (1 + ε) ^ 2 / 4 := by
          intro k hk
          have hk_in : k ∈ Icc 1 m := by
            simp only [mem_Icc] at hk ⊢
            omega
          have hQk_nonneg : 0 ≤ ∑ i ∈ Icc 1 k, q i := by
            apply sum_nonneg
            intro i hi
            apply hq i
            simp only [mem_Icc] at hi hk_in ⊢
            omega
          have hPk_le1 : ∑ j ∈ Icc 1 k, p j ≤ 1 := by
            rw [← hpsum]
            apply sum_le_sum_of_subset_of_nonneg
            · intro j hj
              simp only [mem_Icc] at hj hk_in ⊢
              omega
            · intro j hj _
              exact hp j hj
          have hks_k := hks k hk_in
          have hdiff : (∑ i ∈ Icc 1 k, q i) - (∑ j ∈ Icc 1 k, p j) ≤ ε := by
            have := (abs_le.mp hks_k).1
            linarith
          have hsum_nonneg : 0 ≤ (∑ i ∈ Icc 1 k, q i) + (1 - ∑ j ∈ Icc 1 k, p j) := by
            linarith
          have hsum_le : (∑ i ∈ Icc 1 k, q i) + (1 - ∑ j ∈ Icc 1 k, p j) ≤ 1 + ε := by
            linarith
          have hamgm : 4 * ((∑ i ∈ Icc 1 k, q i) * (1 - ∑ j ∈ Icc 1 k, p j)) ≤
              ((∑ i ∈ Icc 1 k, q i) + (1 - ∑ j ∈ Icc 1 k, p j)) ^ 2 := by
            nlinarith [sq_nonneg ((∑ i ∈ Icc 1 k, q i) - (1 - ∑ j ∈ Icc 1 k, p j))]
          have hsq : ((∑ i ∈ Icc 1 k, q i) + (1 - ∑ j ∈ Icc 1 k, p j)) ^ 2 ≤ (1 + ε) ^ 2 := by
            nlinarith
          linarith
        calc
          ∑ k ∈ Icc 1 (m - 1), (∑ i ∈ Icc 1 k, q i) * (1 - ∑ j ∈ Icc 1 k, p j)
              ≤ ∑ _k ∈ Icc 1 (m - 1), ((1 + ε) ^ 2 / 4) := sum_le_sum hterm
          _ = ((Icc 1 (m - 1)).card : ℝ) * ((1 + ε) ^ 2 / 4) := by
              rw [sum_const, nsmul_eq_mul]
          _ = ((m : ℝ) - 1) * ((1 + ε) ^ 2 / 4) := by
              rw [Nat.card_Icc]
              have hcard : m - 1 + 1 - 1 = m - 1 := by omega
              rw [hcard, Nat.cast_sub hm]
              simp
      -- Combine Steps 1, 2, 3
      calc
        ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * f ((j : ℝ) - i)
            ≤ (f ((m : ℝ) - 1) / ((m : ℝ) - 1)) *
                ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * max ((j : ℝ) - i) 0 := hstep1
        _ = (f ((m : ℝ) - 1) / ((m : ℝ) - 1)) *
              ∑ k ∈ Icc 1 (m - 1), (∑ i ∈ Icc 1 k, q i) * (1 - ∑ j ∈ Icc 1 k, p j) := by
            rw [hstep2]
        _ ≤ (f ((m : ℝ) - 1) / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * ((1 + ε) ^ 2 / 4)) := by
            exact mul_le_mul_of_nonneg_left hstep3 (div_nonneg hfm_nonneg hm_pos.le)
        _ = (1 + ε) ^ 2 / 4 * f ((m : ℝ) - 1) := by
            field_simp [hm_pos.ne']
    · -- Part 2: Tightness for 0 ≤ ε ≤ 1
      intro ε hε0 hε1
      let p : ℕ → ℝ := fun i => if i = 1 then (1 - ε) / 2 else if i = m then (1 + ε) / 2 else 0
      let q : ℕ → ℝ := fun i => if i = 1 then (1 + ε) / 2 else if i = m then (1 - ε) / 2 else 0
      have h1ne : (1 : ℕ) ≠ m := by omega
      have h1_in : 1 ∈ Icc 1 m := mem_Icc.mpr ⟨le_rfl, hm⟩
      have hm_in : m ∈ Icc 1 m := mem_Icc.mpr ⟨hm, le_rfl⟩
      have hpsum_calc : ∀ k ∈ Icc 1 m, ∑ i ∈ Icc 1 k, p i = if k = m then 1 else (1 - ε) / 2 := by
        intro k hk
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        have hkm : k ≤ m := (mem_Icc.mp hk).2
        by_cases hkeq : k = m
        · rw [hkeq]
          simp only [↓reduceIte]
          have hsum : ∑ i ∈ Icc 1 m, p i = p 1 + p m := by
            rw [← sum_subset (s₁ := {1, m})]
            · rw [sum_pair h1ne]
            · intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · intro x _ hx
              simp only [mem_insert, mem_singleton, not_or] at hx
              simp [p, hx.1, hx.2]
          rw [hsum]
          simp only [p, ↓reduceIte, h1ne.symm]
          ring
        · simp only [hkeq, ↓reduceIte]
          have hsum : ∑ i ∈ Icc 1 k, p i = p 1 := by
            rw [sum_eq_single 1]
            · intro b hb hb1
              have hbm : b ≠ m := by
                have := (mem_Icc.mp hb).2
                omega
              simp [p, hb1, hbm]
            · intro hnot
              exact absurd (mem_Icc.mpr ⟨le_rfl, hk1⟩) hnot
          rw [hsum]
          simp [p]
      have hqsum_calc : ∀ k ∈ Icc 1 m, ∑ i ∈ Icc 1 k, q i = if k = m then 1 else (1 + ε) / 2 := by
        intro k hk
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        have hkm : k ≤ m := (mem_Icc.mp hk).2
        by_cases hkeq : k = m
        · rw [hkeq]
          simp only [↓reduceIte]
          have hsum : ∑ i ∈ Icc 1 m, q i = q 1 + q m := by
            rw [← sum_subset (s₁ := {1, m})]
            · rw [sum_pair h1ne]
            · intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · intro x _ hx
              simp only [mem_insert, mem_singleton, not_or] at hx
              simp [q, hx.1, hx.2]
          rw [hsum]
          simp only [q, ↓reduceIte, h1ne.symm]
          ring
        · simp only [hkeq, ↓reduceIte]
          have hsum : ∑ i ∈ Icc 1 k, q i = q 1 := by
            rw [sum_eq_single 1]
            · intro b hb hb1
              have hbm : b ≠ m := by
                have := (mem_Icc.mp hb).2
                omega
              simp [q, hb1, hbm]
            · intro hnot
              exact absurd (mem_Icc.mpr ⟨le_rfl, hk1⟩) hnot
          rw [hsum]
          simp [q]
      refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i _
        simp only [p]
        split_ifs <;> linarith
      · intro i _
        simp only [q]
        split_ifs <;> linarith
      · simpa using hpsum_calc m hm_in
      · simpa using hqsum_calc m hm_in
      · intro k hk
        rw [hpsum_calc k hk, hqsum_calc k hk]
        split_ifs
        · simpa using hε0
        · have hval : (1 - ε) / 2 - (1 + ε) / 2 = -ε := by ring
          rw [hval, abs_neg, abs_of_nonneg hε0]
      · -- Double sum equals q 1 * p m * f(m - 1)
        have houter : ∑ j ∈ Icc 1 m, ∑ i ∈ Icc 1 m, q i * p j * f ((j : ℝ) - i) =
            ∑ i ∈ Icc 1 m, q i * p m * f ((m : ℝ) - i) := by
          rw [sum_eq_single m]
          · intro j hj hjm
            by_cases hj1 : j = 1
            · subst hj1
              apply sum_eq_zero
              intro i hi
              have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
              simp only [Nat.cast_one]
              rw [hf0 _ (by linarith)]
              ring
            · apply sum_eq_zero
              intro i _
              simp [p, hj1, hjm]
          · intro hnot
            exact absurd hm_in hnot
        rw [houter, sum_eq_single 1]
        · simp only [q, p, ↓reduceIte, h1ne.symm, Nat.cast_one]
          ring
        · intro i hi hi1
          by_cases him : i = m
          · subst him
            rw [sub_self, hf0 0 le_rfl]
            ring
          · simp [q, hi1, him]
        · intro hnot
          exact absurd h1_in hnot
