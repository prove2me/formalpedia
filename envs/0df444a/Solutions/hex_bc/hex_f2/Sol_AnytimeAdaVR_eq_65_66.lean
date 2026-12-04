-- Prove2me | solution 1 for AnytimeAdaVR.eq_65_66
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:05:25.740997+00:00
-- url     : https://prove2.me/submissions/2b17153f-9f84-4b4b-97b5-a4ba9bec4e3a

import Mathlib
import Definitions.hex_a9.hex_29.Def_AnytimeAdaVR_coefCgamma
import Definitions.hex_81.hex_92.Def_AnytimeAdaVR_coefD0

open AnytimeAdaVR

namespace AnytimeAdaVRAux

theorem nine_pow (γ : ℝ) (hγ : γ = 1 / 4 ∨ γ = 1 / 3) :
    0 ≤ (9 : ℝ) ^ γ ∧ (9 : ℝ) ^ γ ≤ 21 / 10 := by
  have e3 : (((21 / 10 : ℝ)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 21 / 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h9 : (9 : ℝ) ≤ (21 / 10 : ℝ) ^ (3 : ℕ) := by norm_num
  have h3 : (9 : ℝ) ^ (1 / 3 : ℝ) ≤ 21 / 10 := by
    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 9) h9 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [e3] at this
    exact this
  refine ⟨Real.rpow_nonneg (by norm_num) _, ?_⟩
  rcases hγ with h | h
  · rw [h]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) h3
  · rw [h]
    exact h3

theorem main (W Δf L σ Λ γ : ℝ) (hW : 1 ≤ W) (hΔ0 : 0 ≤ Δf) (hΔ : Δf ≤ W) (hL0 : 0 ≤ L)
    (hL : L ≤ Real.sqrt W) (hσ : 0 ≤ σ) (hΛ : 0 ≤ Λ) (hsum : σ ^ 2 + Λ ^ 2 ≤ W)
    (hγ : γ = 1 / 4 ∨ γ = 1 / 3) :
    coefCgamma γ Δf L σ Λ ≤ 2 * 10 ^ 8 * W ^ (5 / 2 : ℝ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt W := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by linarith
  have hs1 : 1 ≤ s := by
    rw [hs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hW
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 = W := by rw [hs]; exact Real.sq_sqrt hW0
  have hW52 : W ^ (5 / 2 : ℝ) = s ^ 5 := by
    rw [← hs2, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast]
    norm_num
  rw [← hs] at hL
  rw [← hs2] at hΔ hsum
  have p12 : s ≤ s ^ 2 := by nlinarith
  have p02 : 1 ≤ s ^ 2 := by nlinarith
  have p23 : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
  have p13 : s ≤ s ^ 3 := le_trans p12 p23
  have p24 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
  have p45 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  -- e
  obtain ⟨e, he⟩ : ∃ e, e = coefE σ Λ := ⟨_, rfl⟩
  have hedef : e = 4 * Real.sqrt (σ ^ 2 + Λ ^ 2) := by rw [he]; rfl
  have he0 : 0 ≤ e := by rw [hedef]; positivity
  have he4 : e ≤ 4 * s := by
    rw [hedef]
    have h1 : Real.sqrt (σ ^ 2 + Λ ^ 2) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_sq hs0.le] at h1
    linarith
  have he2 : e ^ 2 ≤ 16 * s ^ 2 := by
    have := pow_le_pow_left₀ he0 he4 2
    linarith
  -- c
  obtain ⟨c, hc⟩ : ∃ c, c = e + L / 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hc45 : c ≤ 9 / 2 * s := by rw [hc]; linarith
  obtain ⟨z, hz⟩ : ∃ z, z = 9 * c / 2 := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; linarith
  have hz20 : z ≤ 81 / 4 * s := by rw [hz]; linarith
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = Real.log (max 1 z) := ⟨_, rfl⟩
  have hl10 : 0 ≤ l1 := by rw [hl1]; exact Real.log_nonneg (le_max_left _ _)
  have hl1z : l1 ≤ z := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 z))
    have h2 : max 1 z ≤ 1 + z := max_le (by linarith) (by linarith)
    rw [hl1]
    linarith
  -- K
  obtain ⟨K, hK⟩ : ∃ K, K = coefK Δf L σ Λ := ⟨_, rfl⟩
  have hKdef : K = 2 + Δf / 2 + c + z * l1 := by
    rw [hK, hl1, hz, hc, he]
    rfl
  have hzl0 : 0 ≤ z * l1 := mul_nonneg hz0 hl10
  have hzl : z * l1 ≤ 81 / 4 * s * (81 / 4 * s) :=
    le_trans (mul_le_mul_of_nonneg_left hl1z hz0) (mul_le_mul hz20 hz20 hz0 (by positivity))
  have hK2 : 2 ≤ K := by rw [hKdef]; linarith
  have hK418 : K ≤ 418 * s ^ 2 := by
    rw [hKdef]
    linarith
  obtain ⟨lK, hlK⟩ : ∃ lK, lK = Real.log K := ⟨_, rfl⟩
  have hlK0 : 0 ≤ lK := by rw [hlK]; exact Real.log_nonneg (by linarith)
  have hlK418 : lK ≤ 418 * s ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < K by linarith)
    rw [hlK]
    linarith
  have hm0 : 0 ≤ 9 * lK + 2 := by linarith
  have hm : 9 * lK + 2 ≤ 3764 * s ^ 2 := by linarith
  -- A
  obtain ⟨A, hA⟩ : ∃ A, A = coefA Δf L σ Λ := ⟨_, rfl⟩
  have hAdef : A = K ^ 2 + e ^ 2 / 4 * (9 * lK + 2) := by
    rw [hA, hlK, hK, he]
    rfl
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hAub : A ≤ 190000 * s ^ 4 := by
    have h1 : K ^ 2 ≤ (418 * s ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hK418 2
    have h2 : e ^ 2 / 4 * (9 * lK + 2) ≤ 4 * s ^ 2 * (3764 * s ^ 2) :=
      mul_le_mul (by linarith) hm hm0 (by positivity)
    rw [hAdef]
    linarith [pow_pos hs0 4]
  -- V
  obtain ⟨V, hV⟩ : ∃ V, V = coefV Δf L σ Λ := ⟨_, rfl⟩
  have hVdef : V = 2 * L * (Δf + c * (9 * lK + 2)) := by
    rw [hV, hlK, hK, hc, he]
    rfl
  have hin0 : 0 ≤ Δf + c * (9 * lK + 2) := by positivity
  have hin : Δf + c * (9 * lK + 2) ≤ 16939 * s ^ 3 := by
    have h1 : c * (9 * lK + 2) ≤ 9 / 2 * s * (3764 * s ^ 2) :=
      mul_le_mul hc45 hm hm0 (by positivity)
    linarith
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have hVub : V ≤ 34000 * s ^ 4 := by
    have h1 : 2 * L * (Δf + c * (9 * lK + 2)) ≤ 2 * s * (16939 * s ^ 3) :=
      mul_le_mul (by linarith) hin hin0 (by positivity)
    rw [hVdef]
    linarith [pow_pos hs0 4]
  have hsqrt : Real.sqrt (A * V) ≤ 80400 * s ^ 4 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : A * V ≤ 190000 * s ^ 4 * (34000 * s ^ 4) :=
      mul_le_mul hAub hVub hV0 (by positivity)
    linarith [pow_pos hs0 8]
  -- second term
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = Real.sqrt 2 := ⟨_, rfl⟩
  have hr20 : 0 ≤ r2 := by rw [hr2]; positivity
  have hr2ub : r2 ≤ 142 / 100 := by
    rw [hr2, Real.sqrt_le_iff]
    constructor <;> norm_num
  obtain ⟨n9, hn9⟩ : ∃ n9, n9 = (9 : ℝ) ^ γ := ⟨_, rfl⟩
  obtain ⟨hn90, hn9ub⟩ := nine_pow γ hγ
  rw [← hn9] at hn90 hn9ub
  have hq0 : 0 ≤ 4 + e := by linarith
  have hq : 4 + e ≤ 8 * s := by linarith
  have P1 : r2 * n9 ≤ 142 / 100 * (21 / 10) := mul_le_mul hr2ub hn9ub hn90 (by norm_num)
  have P2 : r2 * n9 * (4 + e) ≤ 142 / 100 * (21 / 10) * (8 * s) :=
    mul_le_mul P1 hq hq0 (by norm_num)
  have P3 : r2 * n9 * (4 + e) * A ≤ 142 / 100 * (21 / 10) * (8 * s) * (190000 * s ^ 4) :=
    mul_le_mul P2 hAub hA0 (by positivity)
  have hCdef : coefCgamma γ Δf L σ Λ = 12 * Real.sqrt (A * V) + 16 * r2 * n9 * (4 + e) * A := by
    rw [hA, hV, hr2, hn9, he]
    rfl
  rw [hCdef, hW52]
  linarith [pow_pos hs0 5]

end AnytimeAdaVRAux

theorem solution :
    (∀ W Δf L σ Λ γ : ℝ, 1 ≤ W → 0 ≤ Δf → Δf ≤ W → 0 ≤ L → L ≤ Real.sqrt W → 0 ≤ σ → 0 ≤ Λ →
      σ ^ 2 + Λ ^ 2 ≤ W → (γ = 1 / 4 ∨ γ = 1 / 3) →
        coefCgamma γ Δf L σ Λ ≤ 2 * 10 ^ 8 * W ^ (5 / 2 : ℝ)) ∧
    (∀ Δf L σ Lbar : ℝ, 0 ≤ Δf → 0 ≤ L → 0 ≤ σ → 0 ≤ Lbar →
      coefCgamma (1 / 4) Δf L σ L ≤ 2 * 10 ^ 8 * (1 + Δf + L ^ 2 + σ ^ 2) ^ (5 / 2 : ℝ) ∧
      coefCgamma (1 / 3) Δf L σ Lbar ≤
        2 * 10 ^ 8 * (1 + Δf + L ^ 2 + σ ^ 2 + Lbar ^ 2) ^ (5 / 2 : ℝ) ∧
      coefD0 Δf L ≤ 4 * (1 + Δf + L ^ 2)) := by
  refine ⟨fun W Δf L σ Λ γ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    AnytimeAdaVRAux.main W Δf L σ Λ γ h1 h2 h3 h4 h5 h6 h7 h8 h9, ?_⟩
  intro Δf L σ Lbar hΔ hL hσ hLb
  have hLsq : ∀ W : ℝ, L ^ 2 ≤ W → L ≤ Real.sqrt W := fun W h => by
    calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL).symm
      _ ≤ Real.sqrt W := Real.sqrt_le_sqrt h
  refine ⟨?_, ?_, ?_⟩
  · exact AnytimeAdaVRAux.main _ Δf L σ L (1 / 4) (by nlinarith [sq_nonneg L, sq_nonneg σ])
      hΔ (by nlinarith [sq_nonneg L, sq_nonneg σ]) hL
      (hLsq _ (by nlinarith [sq_nonneg σ])) hσ hL (by linarith) (Or.inl rfl)
  · exact AnytimeAdaVRAux.main _ Δf L σ Lbar (1 / 3)
      (by nlinarith [sq_nonneg L, sq_nonneg σ, sq_nonneg Lbar])
      hΔ (by nlinarith [sq_nonneg L, sq_nonneg σ, sq_nonneg Lbar]) hL
      (hLsq _ (by nlinarith [sq_nonneg σ, sq_nonneg Lbar])) hσ hLb
      (by nlinarith [sq_nonneg L]) (Or.inr rfl)
  · unfold coefD0
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * L)))
    have h2 : max 1 (2 * L) ≤ 1 + 2 * L := max_le (by linarith) (by linarith)
    have h3 : 2 * L * Real.log (max 1 (2 * L)) ≤ 2 * L * (2 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
