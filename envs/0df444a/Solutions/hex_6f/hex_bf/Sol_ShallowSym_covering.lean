-- Prove2me | solution 1 for ShallowSym.covering
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:16:36.944317+00:00
-- url     : https://prove2.me/submissions/0bd60269-e34c-4c94-a9dc-d77ceb97f6f2

import Mathlib

lemma covering_count {Ω α : Type*} [Fintype Ω] (passes : Ω → α → Bool) (x : α) (T : ℕ) :
    ((Finset.univ.filter (fun ω : Fin T → Ω => ∀ i, passes (ω i) x = false)).card : ℝ) =
      ((Finset.univ.filter (fun w : Ω => passes w x = false)).card : ℝ) ^ T := by
  have : (Finset.univ.filter (fun ω : Fin T → Ω => ∀ i, passes (ω i) x = false)) =
      Fintype.piFinset (fun _ => Finset.univ.filter (fun w : Ω => passes w x = false)) := by
    ext ω; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp

theorem solution {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (passes : Ω → α → Bool)
    (X : Finset α) (n : ℕ) (hX : X.card ≤ 2 ^ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpass : ∀ x ∈ X,
      p * (Fintype.card Ω : ℝ) ≤ ((Finset.univ.filter (fun ω => passes ω x = true)).card : ℝ))
    (T : ℕ) :
    (∑ ω : Fin T → Ω, ((X.filter (fun x => ∀ i, passes (ω i) x = false)).card : ℝ)) /
        (Fintype.card Ω : ℝ) ^ T ≤ (2 : ℝ) ^ n * (1 - p) ^ T ∧
    (2 : ℝ) ^ n * (1 - p) ^ T ≤ (2 : ℝ) ^ n * Real.exp (-(p * T)) ∧
    (1 ≤ T → (n : ℝ) ≤ p * T →
      (2 : ℝ) ^ n * Real.exp (-(p * T)) < 1 ∧
        ∃ ω : Fin T → Ω, ∀ x ∈ X, ∃ i, passes (ω i) x = true) := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hNT : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ T := pow_pos hN T
  -- the sum equals ∑_x (#failing tests)^T
  have hsum : (∑ ω : Fin T → Ω, ((X.filter (fun x => ∀ i, passes (ω i) x = false)).card : ℝ)) =
      ∑ x ∈ X, ((Finset.univ.filter (fun w : Ω => passes w x = false)).card : ℝ) ^ T := by
    simp_rw [← covering_count passes _ T, Finset.natCast_card_filter]
    exact Finset.sum_comm
  have hfail : ∀ x ∈ X, ((Finset.univ.filter (fun w : Ω => passes w x = false)).card : ℝ) ≤
      (1 - p) * Fintype.card Ω := by
    intro x hx
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Ω)) (fun w => passes w x = true)
    have h2 : (Finset.univ.filter (fun w : Ω => ¬ passes w x = true)) =
        Finset.univ.filter (fun w : Ω => passes w x = false) := by
      ext w; simp
    rw [h2, Finset.card_univ] at h
    have h3 : ((Finset.univ.filter (fun w : Ω => passes w x = true)).card : ℝ) +
        ((Finset.univ.filter (fun w : Ω => passes w x = false)).card : ℝ) = Fintype.card Ω := by
      exact_mod_cast h
    have := hpass x hx
    nlinarith
  have hp1' : 0 ≤ 1 - p := by linarith
  have part1 : (∑ ω : Fin T → Ω, ((X.filter (fun x => ∀ i, passes (ω i) x = false)).card : ℝ)) /
        (Fintype.card Ω : ℝ) ^ T ≤ (2 : ℝ) ^ n * (1 - p) ^ T := by
    rw [div_le_iff₀ hNT, hsum]
    calc ∑ x ∈ X, ((Finset.univ.filter (fun w : Ω => passes w x = false)).card : ℝ) ^ T
        ≤ ∑ x ∈ X, ((1 - p) * Fintype.card Ω) ^ T :=
          Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (Nat.cast_nonneg _) (hfail x hx) T
      _ = (X.card : ℝ) * ((1 - p) ^ T * (Fintype.card Ω : ℝ) ^ T) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      _ ≤ (2 : ℝ) ^ n * ((1 - p) ^ T * (Fintype.card Ω : ℝ) ^ T) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hX
      _ = (2 : ℝ) ^ n * (1 - p) ^ T * (Fintype.card Ω : ℝ) ^ T := by ring
  have part2 : (2 : ℝ) ^ n * (1 - p) ^ T ≤ (2 : ℝ) ^ n * Real.exp (-(p * T)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ T ≤ Real.exp (-p) ^ T := pow_le_pow_left₀ hp1' h1 T
      _ = Real.exp (-(p * T)) := by rw [← Real.exp_nat_mul]; ring_nf
  refine ⟨part1, part2, fun hT hnp => ?_⟩
  have part3 : (2 : ℝ) ^ n * Real.exp (-(p * T)) < 1 := by
    have hpT : 0 < p * T := mul_pos hp0 (by exact_mod_cast hT)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, one_mul]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    · have h2e : (2 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have hlt : (2 : ℝ) ^ n < Real.exp 1 ^ n := pow_lt_pow_left₀ h2e (by norm_num) hn.ne'
      have hle : Real.exp 1 ^ n ≤ Real.exp (p * T) := by
        rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr hnp
      have hpos := Real.exp_pos (-(p * T))
      calc (2 : ℝ) ^ n * Real.exp (-(p * T)) < Real.exp (p * T) * Real.exp (-(p * T)) :=
            mul_lt_mul_of_pos_right (hlt.trans_le hle) hpos
        _ = 1 := by rw [← Real.exp_add]; simp
  refine ⟨part3, ?_⟩
  by_contra hcon
  push Not at hcon
  have hge : ∀ ω : Fin T → Ω, (1 : ℝ) ≤ ((X.filter (fun x => ∀ i, passes (ω i) x = false)).card : ℝ) := by
    intro ω
    obtain ⟨x, hx, hxi⟩ := hcon ω
    have : x ∈ X.filter (fun x => ∀ i, passes (ω i) x = false) := by
      simp only [Finset.mem_filter]; exact ⟨hx, fun i => by simpa using hxi i⟩
    exact_mod_cast Finset.card_pos.mpr ⟨x, this⟩
  have hbig : (Fintype.card Ω : ℝ) ^ T ≤
      ∑ ω : Fin T → Ω, ((X.filter (fun x => ∀ i, passes (ω i) x = false)).card : ℝ) := by
    calc (Fintype.card Ω : ℝ) ^ T = ∑ _ω : Fin T → Ω, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun ω _ => hge ω
  have := (div_lt_iff₀ hNT).mp (lt_of_le_of_lt (part1.trans part2) part3)
  linarith
