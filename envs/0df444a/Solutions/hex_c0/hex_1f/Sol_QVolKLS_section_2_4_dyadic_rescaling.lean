-- Prove2me | solution 1 for QVolKLS.section_2_4_dyadic_rescaling
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:11:06.679192+00:00
-- url     : https://prove2.me/submissions/ab79edb4-2276-4e85-b1b0-8e6c29e8ffea

import Definitions.hex_72.hex_ce.Def_QVolKLS_IsConvexBody

set_option autoImplicit false

open QVolKLS

/-- Powers of `1/2` become arbitrarily small. -/
private lemma exists_inv_two_pow_lt (δ : ℝ) (hδ : 0 < δ) : ∃ p : ℕ, 1 / (2 : ℝ) ^ p < δ := by
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨p, by rwa [one_div_pow] at hp⟩

/-- Every real number has a dyadic approximation within any positive tolerance. -/
private lemma exists_dyadic_near (x δ : ℝ) (hδ : 0 < δ) : ∃ y : ℝ, IsDyadic y ∧ |y - x| ≤ δ := by
  obtain ⟨p, hp⟩ := exists_inv_two_pow_lt δ hδ
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨(⌊x * 2 ^ p⌋ : ℝ) / 2 ^ p, ⟨⌊x * 2 ^ p⌋, p, rfl⟩, ?_⟩
  have h1 : (⌊x * 2 ^ p⌋ : ℝ) ≤ x * 2 ^ p := Int.floor_le _
  have h3 : x * 2 ^ p < (⌊x * 2 ^ p⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow : x - 1 / 2 ^ p < (⌊x * 2 ^ p⌋ : ℝ) / 2 ^ p := by
    rw [lt_div_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  have hup : (⌊x * 2 ^ p⌋ : ℝ) / 2 ^ p ≤ x := by
    rw [div_le_iff₀ h2]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Every nondegenerate closed interval contains a dyadic number. -/
private lemma exists_dyadic_mem (a b : ℝ) (hab : a < b) : ∃ y : ℝ, IsDyadic y ∧ a ≤ y ∧ y ≤ b := by
  obtain ⟨p, hp⟩ := exists_inv_two_pow_lt (b - a) (by linarith)
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨(⌈a * 2 ^ p⌉ : ℝ) / 2 ^ p, ⟨⌈a * 2 ^ p⌉, p, rfl⟩, ?_, ?_⟩
  · rw [le_div_iff₀ h2]
    exact Int.le_ceil _
  · have h3 : (⌈a * 2 ^ p⌉ : ℝ) < a * 2 ^ p + 1 := Int.ceil_lt_add_one _
    have : (⌈a * 2 ^ p⌉ : ℝ) / 2 ^ p < a + 1 / 2 ^ p := by
      rw [div_lt_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
      linarith
    linarith

theorem solution (d : ℕ) (K : Set (Euc d)) (xc : Euc d) (r R : ℝ)
    (hr : 0 < r) (hrR : r ≤ R) (hin : Metric.ball xc r ⊆ K)
    (hout : K ⊆ Metric.closedBall xc R) :
    (∀ (xt : Euc d) (rt Rt : ℝ), ‖xt - xc‖ ≤ r / 8 → r / 4 ≤ rt → rt ≤ r / 2 →
        R + r / 8 ≤ Rt → Rt ≤ 2 * (R + r / 8) →
        Metric.ball xt rt ⊆ K ∧ K ⊆ Metric.closedBall xt Rt ∧ Rt / rt ≤ 9 * R / r) ∧
    (∃ (xt : Euc d) (rt Rt : ℝ), (∀ j, IsDyadic (xt j)) ∧ IsDyadic rt ∧ IsDyadic Rt ∧
        ‖xt - xc‖ ≤ r / 8 ∧ r / 4 ≤ rt ∧ rt ≤ r / 2 ∧ R + r / 8 ≤ Rt ∧
        Rt ≤ 2 * (R + r / 8)) := by
  constructor
  · intro xt rt Rt hxt hrt1 hrt2 hRt1 hRt2
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      apply hin
      rw [Metric.mem_ball] at hy ⊢
      have h : dist xt xc ≤ r / 8 := by rw [dist_eq_norm]; exact hxt
      calc dist y xc ≤ dist y xt + dist xt xc := dist_triangle _ _ _
        _ < r := by linarith
    · intro y hy
      have hy' := hout hy
      rw [Metric.mem_closedBall] at hy' ⊢
      have h : dist xc xt ≤ r / 8 := by rw [dist_comm, dist_eq_norm]; exact hxt
      calc dist y xt ≤ dist y xc + dist xc xt := dist_triangle _ _ _
        _ ≤ Rt := by linarith
    · have hrt0 : 0 < rt := by linarith
      rw [div_le_div_iff₀ hrt0 hr]
      nlinarith
  · obtain ⟨rt, hrt, hrt1, hrt2⟩ := exists_dyadic_mem (r / 4) (r / 2) (by linarith)
    obtain ⟨Rt, hRt, hRt1, hRt2⟩ :=
      exists_dyadic_mem (R + r / 8) (2 * (R + r / 8)) (by linarith)
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    set δ : ℝ := r / (8 * ((d : ℝ) + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hnear : ∀ j : Fin d, ∃ y : ℝ, IsDyadic y ∧ |y - xc j| ≤ δ :=
      fun j => exists_dyadic_near (xc j) δ hδ
    choose y hy using hnear
    refine ⟨WithLp.toLp 2 y, rt, Rt, fun j => ?_, hrt, hRt, ?_, hrt1, hrt2, hRt1, hRt2⟩
    · simpa using (hy j).1
    · rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j, ‖(WithLp.toLp 2 y - xc) j‖ ^ 2 ≤ (r / 8) ^ 2 := by
        calc ∑ j, ‖(WithLp.toLp 2 y - xc) j‖ ^ 2 ≤ ∑ _j : Fin d, δ ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              have h1 := (hy j).2
              have h0 : 0 ≤ |y j - xc j| := abs_nonneg _
              have h2 : ‖(WithLp.toLp 2 y - xc) j‖ = |y j - xc j| := by
                simp [Real.norm_eq_abs]
              rw [h2]
              nlinarith
          _ = d * δ ^ 2 := by simp
          _ ≤ (r / 8) ^ 2 := by
              rw [hδdef, div_pow, mul_pow, div_pow, ← mul_div_assoc,
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_nonneg (sq_nonneg r) (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 + d + 1)]
      calc √(∑ j, ‖(WithLp.toLp 2 y - xc) j‖ ^ 2) ≤ √((r / 8) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = r / 8 := Real.sqrt_sq (by linarith)
