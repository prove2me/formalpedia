-- Prove2me | solution 1 for ObsArrivalPricing.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:23:32.87704+00:00
-- url     : https://prove2.me/submissions/b8ab1493-10e2-4b8a-b409-7e7bd2dbf71e

import Mathlib
import Definitions.hex_02.hex_4d.Def_ObsArrivalPricing_PeriodicPolicy
import Theorems.hex_19.hex_59.Thm_ObsArrivalPricing_buyer_problem_solvable
import Theorems.hex_53.hex_9f.Thm_ObsArrivalPricing_phat_feasible

open MeasureTheory Set Filter Topology ObsArrivalPricing
open scoped ENNReal

private lemma phase_pos {T : ℝ} (hT : 0 < T) (x : ℝ) : 0 < phase T x := by
  have h2T : 0 < 2 * T := by linarith
  simp only [phase, dif_pos hT]
  exact (toIocMod_mem_Ioc h2T 0 x).1

private lemma phase_le {T : ℝ} (hT : 0 < T) (x : ℝ) : phase T x ≤ 2 * T := by
  have h2T : 0 < 2 * T := by linarith
  simp only [phase, dif_pos hT]
  simpa using (toIocMod_mem_Ioc h2T 0 x).2

private lemma phase_add_zsmul {T : ℝ} (hT : 0 < T) (x : ℝ) (k : ℤ) :
    phase T (x + k * (2 * T)) = phase T x := by
  have h2T : 0 < 2 * T := by linarith
  simp only [phase, dif_pos hT]
  have h : x + k * (2 * T) = x + k • (2 * T) := by simp [zsmul_eq_mul]
  rw [h, toIocMod_add_zsmul]

private lemma phase_sub_two_mul {T : ℝ} (hT : 0 < T) (x : ℝ) :
    phase T (x - 2 * T) = phase T x := by
  have h := phase_add_zsmul hT x (-1)
  simpa [sub_eq_add_neg] using h

private lemma phase_eq_self {T : ℝ} (hT : 0 < T) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 2 * T) :
    phase T x = x := by
  have h2T : 0 < 2 * T := by linarith
  simp only [phase, dif_pos hT]
  exact toIocMod_eq_self h2T |>.mpr ⟨hx0, by linarith⟩

private lemma exists_zsmul_phase {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ k : ℤ, x = phase T x + k * (2 * T) := by
  have h2T : 0 < 2 * T := by linarith
  refine ⟨toIocDiv h2T 0 x, ?_⟩
  simp only [phase, dif_pos hT]
  have h := toIocMod_add_toIocDiv_zsmul h2T 0 x
  simp only [zsmul_eq_mul] at h
  linarith

private lemma rev_nonneg {vbar δ μ : ℝ} (hμ : 0 < μ) {q : ℝ → ℝ} (hq : IsAdmissible vbar q)
    {τ : ℝ} (hτ : 0 ≤ τ) (v : ℝ) : 0 ≤ rev δ μ q τ v := by
  unfold rev
  cases hpt : purchaseTime μ q τ v with
  | none => exact le_rfl
  | some t =>
    have ht : IsPurchase μ q τ v t := (buyer_problem_solvable hμ hq hτ v).2 t |>.mp hpt
    exact mul_nonneg (Real.exp_nonneg _) (hq.2.1 t (le_trans hτ ht.1)).1

private lemma shiftedPolicy_sub_two_mul {p : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (t0 t : ℝ) :
    shiftedPolicy p T t0 (t - 2 * T) = shiftedPolicy p T t0 t := by
  simp only [shiftedPolicy, phat]
  have h : t - 2 * T + t0 = (t + t0) - 2 * T := by ring
  rw [h, phase_sub_two_mul hT]

theorem solution (I : ProblemInstance) {T : ℝ} (hT : 0 < T) {t0 : ℝ} (ht0 : 0 ≤ t0)
    {p : ℝ → ℝ} (hp : IsAdmissible I.vbar p) (v : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hblock : phase T (τ + t0) ≤ T) :
    Real.exp (-I.δ * (τ + (T - phase T (τ + t0)))) * revUpTo I.δ I.μ p T v ≤
      rev I.δ I.μ (shiftedPolicy p T t0) τ v := by
  have hμ : 0 < I.μ := lt_of_le_of_lt I.δ_nonneg I.δ_lt_μ
  have hphat : IsAdmissible I.vbar (shiftedPolicy p T t0) := (phat_feasible hT hp).1 t0 ht0
  set s := phase T (τ + t0) with hs_def
  set b := τ + (T - s) with hb_def
  have hs_pos : 0 < s := phase_pos hT (τ + t0)
  have hτ_le_b : τ ≤ b := by linarith
  have hb_nonneg : 0 ≤ b := le_trans hτ hτ_le_b
  obtain ⟨k, hk⟩ := exists_zsmul_phase hT (τ + t0)
  -- Price evaluations for shiftedPolicy around the block end b
  have hprice_block : ∀ t, τ ≤ t → t ≤ b → shiftedPolicy p T t0 t = p 0 := by
    intro t ht1 ht2
    have h1 : t + t0 = (t - τ + s) + k * (2 * T) := by linarith
    have hph : phase T (t + t0) = t - τ + s := by
      rw [h1, phase_add_zsmul hT, phase_eq_self hT (by linarith) (by linarith)]
    simp only [shiftedPolicy, phat, hph]
    rw [if_pos (by linarith)]
  have hprice_open : ∀ t, b < t → t < b + T → shiftedPolicy p T t0 t = p (t - b) := by
    intro t ht1 ht2
    have h1 : t + t0 = (t - b + T) + k * (2 * T) := by linarith
    have hph : phase T (t + t0) = t - b + T := by
      rw [h1, phase_add_zsmul hT, phase_eq_self hT (by linarith) (by linarith)]
    simp only [shiftedPolicy, phat, hph]
    rw [if_neg (by linarith), if_pos (by linarith)]
    ring_nf
  have hprice_end : shiftedPolicy p T t0 (b + T) = min (p 0) (p T) := by
    have h1 : b + T + t0 = 2 * T + k * (2 * T) := by linarith
    have hph : phase T (b + T + t0) = 2 * T := by
      rw [h1, phase_add_zsmul hT, phase_eq_self hT (by linarith) le_rfl]
    simp only [shiftedPolicy, phat, hph]
    rw [if_neg (by linarith), if_neg (by linarith)]
  have hprice_next_block : ∀ t, b + T < t → t < τ + 2 * T → shiftedPolicy p T t0 t = p 0 := by
    intro t ht1 ht2
    have h1 : t + t0 = (t - (b + T)) + (k + 1 : ℤ) * (2 * T) := by
      push_cast; linarith
    have hph : phase T (t + t0) = t - (b + T) := by
      rw [h1, phase_add_zsmul hT, phase_eq_self hT (by linarith) (by linarith)]
    simp only [shiftedPolicy, phat, hph]
    rw [if_pos (by linarith)]
  -- Case split on revUpTo
  have hrev_nn : 0 ≤ rev I.δ I.μ (shiftedPolicy p T t0) τ v := rev_nonneg hμ hphat hτ v
  unfold revUpTo
  cases hpt1 : purchaseTime I.μ p 0 v with
  | none => simpa using hrev_nn
  | some t1 =>
    by_cases ht1_le : t1 ≤ T
    · simp only [ht1_le, ite_true]
      have ht1 : IsPurchase I.μ p 0 v t1 := (buyer_problem_solvable hμ hp le_rfl v).2 t1 |>.mp hpt1
      -- At b + t1, shiftedPolicy price is ≤ p t1
      have hprice_bt1 : shiftedPolicy p T t0 (b + t1) ≤ p t1 := by
        rcases eq_or_lt_of_le ht1.1 with h0 | hpos
        · rw [← h0, add_zero, hprice_block b hτ_le_b le_rfl]
        · rcases eq_or_lt_of_le ht1_le with hT_eq | hlt
          · rw [hT_eq, hprice_end]; exact min_le_right _ _
          · rw [hprice_open (b + t1) (by linarith) (by linarith)]
            simp
      -- Utility at b + t1 under shiftedPolicy is ≥ exp(-μ b) * U(p, t1) ≥ 0
      have hU_bt1 :
          Real.exp (-I.μ * b) * U I.μ p v t1 ≤ U I.μ (shiftedPolicy p T t0) v (b + t1) := by
        unfold U
        have hexp : Real.exp (-I.μ * b) * Real.exp (-I.μ * t1) = Real.exp (-I.μ * (b + t1)) := by
          rw [← Real.exp_add]; ring_nf
        calc Real.exp (-I.μ * b) * (Real.exp (-I.μ * t1) * (v - p t1))
            = Real.exp (-I.μ * (b + t1)) * (v - p t1) := by rw [← mul_assoc, hexp]
          _ ≤ Real.exp (-I.μ * (b + t1)) * (v - shiftedPolicy p T t0 (b + t1)) := by
              gcongr
      have hU_bt1_nn : 0 ≤ U I.μ (shiftedPolicy p T t0) v (b + t1) :=
        le_trans (mul_nonneg (Real.exp_nonneg _) ht1.2.1) hU_bt1
      -- Therefore the buyer purchases under shiftedPolicy at some finite time t2
      have hex2 : ∃ t2, IsPurchase I.μ (shiftedPolicy p T t0) τ v t2 :=
        (buyer_problem_solvable hμ hphat hτ v).1.mpr ⟨b + t1, by linarith [ht1.1], hU_bt1_nn⟩
      obtain ⟨t2, ht2⟩ := hex2
      have hpt2 : purchaseTime I.μ (shiftedPolicy p T t0) τ v = some t2 :=
        (buyer_problem_solvable hμ hphat hτ v).2 t2 |>.mpr ht2
      unfold rev
      rw [hpt2]
      dsimp only
      -- Helper: if t2 > b + T, derive contradiction
      have ht2_le_bT : t2 ≤ b + T := by
        by_contra hgt
        push Not at hgt
        have hv_ge : shiftedPolicy p T t0 t2 ≤ v := by
          have := ht2.2.1
          unfold U at this
          have hexp_pos : 0 < Real.exp (-I.μ * t2) := Real.exp_pos _
          nlinarith
        by_cases hfar : τ + 2 * T ≤ t2
        · -- Shift back by 2T
          have hlt_prev : U I.μ (shiftedPolicy p T t0) v (t2 - 2 * T) <
              U I.μ (shiftedPolicy p T t0) v t2 :=
            ht2.2.2.2 (t2 - 2 * T) (by linarith) (by linarith)
          have hge_prev : U I.μ (shiftedPolicy p T t0) v t2 ≤
              U I.μ (shiftedPolicy p T t0) v (t2 - 2 * T) := by
            unfold U
            rw [shiftedPolicy_sub_two_mul hT]
            have hexp_le : Real.exp (-I.μ * t2) ≤ Real.exp (-I.μ * (t2 - 2 * T)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            exact mul_le_mul_of_nonneg_right hexp_le (by linarith)
          linarith
        · -- t2 lies in the next block (b + T, τ + 2T), where price is p 0 = shiftedPolicy b
          push Not at hfar
          have hp_t2 : shiftedPolicy p T t0 t2 = p 0 := hprice_next_block t2 hgt hfar
          have hp_b : shiftedPolicy p T t0 b = p 0 := hprice_block b hτ_le_b le_rfl
          have hlt_b : U I.μ (shiftedPolicy p T t0) v b < U I.μ (shiftedPolicy p T t0) v t2 :=
            ht2.2.2.2 b hτ_le_b (by linarith)
          have hge_b : U I.μ (shiftedPolicy p T t0) v t2 ≤ U I.μ (shiftedPolicy p T t0) v b := by
            unfold U
            rw [hp_t2, hp_b]
            have hexp_le : Real.exp (-I.μ * t2) ≤ Real.exp (-I.μ * b) :=
              Real.exp_le_exp.mpr (by nlinarith)
            exact mul_le_mul_of_nonneg_right hexp_le (by linarith)
          linarith
      -- Now split into t2 ≤ b, b < t2 < b + T, and t2 = b + T
      by_cases ht2_le_b : t2 ≤ b
      · -- Case 1: buyer purchases during the block [τ, b], at price p 0
        have hp_t2 : shiftedPolicy p T t0 t2 = p 0 := hprice_block t2 ht2.1 ht2_le_b
        rw [hp_t2]
        -- Reveal-preference: p t1 ≤ p 0
        have hv_ge_pt1 : p t1 ≤ v := by
          have := ht1.2.1
          unfold U at this
          have hexp_pos : 0 < Real.exp (-I.μ * t1) := Real.exp_pos _
          nlinarith
        have hpt1_le_p0 : p t1 ≤ p 0 := by
          have hU0 : U I.μ p v 0 ≤ U I.μ p v t1 := ht1.2.2.1 0 le_rfl
          unfold U at hU0
          simp only [mul_zero, Real.exp_zero, one_mul] at hU0
          have hexp_le1 : Real.exp (-I.μ * t1) ≤ 1 := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (by nlinarith [ht1.1])
          have h1 : Real.exp (-I.μ * t1) * (v - p t1) ≤ 1 * (v - p t1) :=
            mul_le_mul_of_nonneg_right hexp_le1 (by linarith)
          linarith
        have hpt1_nn : 0 ≤ p t1 := (hp.2.1 t1 ht1.1).1
        have hexp_comb : Real.exp (-I.δ * b) * Real.exp (-I.δ * t1) =
            Real.exp (-I.δ * (b + t1)) := by
          rw [← Real.exp_add]; ring_nf
        have hexp_le : Real.exp (-I.δ * (b + t1)) ≤ Real.exp (-I.δ * t2) :=
          Real.exp_le_exp.mpr (by nlinarith [I.δ_nonneg, ht1.1])
        calc Real.exp (-I.δ * b) * (Real.exp (-I.δ * t1) * p t1)
            = Real.exp (-I.δ * (b + t1)) * p t1 := by rw [← mul_assoc, hexp_comb]
          _ ≤ Real.exp (-I.δ * t2) * p 0 :=
              mul_le_mul hexp_le hpt1_le_p0 hpt1_nn (Real.exp_nonneg _)
      · push Not at ht2_le_b
        rcases eq_or_lt_of_le ht2_le_bT with ht2_eq_bT | ht2_lt_bT
        · -- Case 3: t2 = b + T
          -- First rule out p 0 ≤ p T (otherwise b has same price p 0 and higher/equal utility)
          have hpT_lt_p0 : p T < p 0 := by
            by_contra hle
            push Not at hle
            have hp_t2 : shiftedPolicy p T t0 t2 = p 0 := by
              rw [ht2_eq_bT, hprice_end, min_eq_left hle]
            have hp_b : shiftedPolicy p T t0 b = p 0 := hprice_block b hτ_le_b le_rfl
            have hv_ge : p 0 ≤ v := by
              have := ht2.2.1
              unfold U at this
              rw [hp_t2] at this
              have hexp_pos : 0 < Real.exp (-I.μ * t2) := Real.exp_pos _
              nlinarith
            have hlt_b : U I.μ (shiftedPolicy p T t0) v b < U I.μ (shiftedPolicy p T t0) v t2 :=
              ht2.2.2.2 b hτ_le_b (by linarith)
            have hge_b : U I.μ (shiftedPolicy p T t0) v t2 ≤ U I.μ (shiftedPolicy p T t0) v b := by
              unfold U
              rw [hp_t2, hp_b]
              exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
            linarith
          have hp_t2 : shiftedPolicy p T t0 t2 = p T := by
            rw [ht2_eq_bT, hprice_end, min_eq_right (le_of_lt hpT_lt_p0)]
          have hU_t2 : U I.μ (shiftedPolicy p T t0) v t2 = Real.exp (-I.μ * b) * U I.μ p v T := by
            unfold U
            rw [hp_t2, ht2_eq_bT, ← mul_assoc, ← Real.exp_add]
            congr 2; ring
          -- Show t1 = T
          have ht1_eq_T : t1 = T := by
            rcases eq_or_lt_of_le ht1_le with h | hlt
            · exact h
            · have hstrict : U I.μ (shiftedPolicy p T t0) v (b + t1) <
                  U I.μ (shiftedPolicy p T t0) v t2 :=
                ht2.2.2.2 (b + t1) (by linarith [ht1.1]) (by linarith)
              have hU_lt : Real.exp (-I.μ * b) * U I.μ p v t1 <
                  Real.exp (-I.μ * b) * U I.μ p v T := by
                linarith
              have hU_lt' : U I.μ p v t1 < U I.μ p v T :=
                lt_of_mul_lt_mul_left hU_lt (Real.exp_nonneg _)
              have hmax := ht1.2.2.1 T (le_of_lt hT)
              linarith
          rw [ht1_eq_T, hp_t2, ht2_eq_bT, ← mul_assoc, ← Real.exp_add]
          have : -I.δ * b + -I.δ * T = -I.δ * (b + T) := by ring
          rw [this]
        · -- Case 2: b < t2 < b + T
          set u := t2 - b with hu_def
          have hp_t2 : shiftedPolicy p T t0 t2 = p u := hprice_open t2 ht2_le_b ht2_lt_bT
          have hU_t2 : U I.μ (shiftedPolicy p T t0) v t2 = Real.exp (-I.μ * b) * U I.μ p v u := by
            unfold U
            rw [hp_t2, ← mul_assoc, ← Real.exp_add]
            congr 2; linarith
          -- Show u = t1
          have hu_eq_t1 : u = t1 := by
            rcases lt_trichotomy u t1 with hlt | heq | hgt
            · have hU_lt : U I.μ p v u < U I.μ p v t1 := ht1.2.2.2 u (by linarith) hlt
              have h1 : Real.exp (-I.μ * b) * U I.μ p v u <
                  Real.exp (-I.μ * b) * U I.μ p v t1 :=
                mul_lt_mul_of_pos_left hU_lt (Real.exp_pos _)
              have hmax := ht2.2.2.1 (b + t1) (by linarith [ht1.1])
              linarith
            · exact heq
            · have hstrict : U I.μ (shiftedPolicy p T t0) v (b + t1) <
                  U I.μ (shiftedPolicy p T t0) v t2 :=
                ht2.2.2.2 (b + t1) (by linarith [ht1.1]) (by linarith)
              have hU_lt : Real.exp (-I.μ * b) * U I.μ p v t1 <
                  Real.exp (-I.μ * b) * U I.μ p v u := by linarith
              have hU_lt' : U I.μ p v t1 < U I.μ p v u :=
                lt_of_mul_lt_mul_left hU_lt (Real.exp_nonneg _)
              have hmax := ht1.2.2.1 u (by linarith)
              linarith
          have ht2_eq : t2 = b + t1 := by linarith
          rw [hp_t2, hu_eq_t1, ht2_eq, ← mul_assoc, ← Real.exp_add]
          have : -I.δ * b + -I.δ * t1 = -I.δ * (b + t1) := by ring
          rw [this]
    · simp only [ht1_le, ite_false, mul_zero]
      exact hrev_nn
