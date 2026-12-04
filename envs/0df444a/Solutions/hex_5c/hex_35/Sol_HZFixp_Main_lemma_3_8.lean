-- Prove2me | solution 1 for HZFixp.Main.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:36:12.343189+00:00
-- url     : https://prove2.me/submissions/78fa134e-13b9-41ae-ba5e-8c9b8f58c004

import Mathlib
import Definitions.hex_ca.hex_e3.Def_HZFixp_Main_Gates

open HZFixp.Main

theorem solution (κ c β a b ℓ u ε T : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b)
    (hℓ : 0 < ℓ) (hℓJ : ℓ ≤ recJ κ c β b) (hJu : recJ κ c β a ≤ u) (hε : 0 < ε)
    (hT : T = (recCenter κ c β a u ε : ℝ)) :
    ∀ x ∈ Set.Icc ℓ u, ∀ y ∈ Set.Icc (0.999 * T) (1.001 * T), ∀ A ∈ Set.Icc a b,
      |recP κ c β T y A| ≤ ε * |gateH 1 x y T| := by
  intro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ A ⟨hA₁, hA₂⟩
  have hm : 0 < a + c := by linarith
  have hmax : max (max 1 (20 * (u + |β|))) (128 * κ * (κ + c) / ((a + c) ^ 2 * ε)) ≤ T := by
    rw [hT]; unfold recCenter; exact_mod_cast Int.le_ceil _
  have hT1 : 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have hT20 : 20 * (u + |β|) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have hTe : 128 * κ * (κ + c) / ((a + c) ^ 2 * ε) ≤ T := le_trans (le_max_right _ _) hmax
  have hTe' : 128 * κ * (κ + c) ≤ T * ((a + c) ^ 2 * ε) := by
    rwa [div_le_iff₀ (by positivity)] at hTe
  have hu : 0 < u := by linarith
  have hβ1 := neg_abs_le β
  have hβ2 := le_abs_self β
  set R := T + β with hR
  have hR1 : 0.95 * T ≤ R := by linarith
  have hR2 : R ≤ 1.05 * T := by linarith
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := by linarith
  set D := recD κ c β T with hD
  have hDe : D = κ + R * c := rfl
  have hD0 : 0 < D := by rw [hDe]; positivity
  have hM : a + c ≤ A + c := by linarith
  -- denominators: Q1 = T·(D y/T + R A), P2 = D + R A
  set Q1 := D * y + T * R * A with hQ1
  set P2 := D + R * A with hP2
  have hyc : 0 ≤ y := by linarith
  have hP1l : 0.999 * T * (R * (A + c)) ≤ Q1 := by
    rw [hQ1, hDe]
    nlinarith [mul_nonneg (mul_nonneg hR0.le hc) (sub_nonneg.2 hy₁), mul_nonneg hκ.le hyc,
      mul_nonneg (mul_nonneg hT0.le hR0.le) (by linarith : (0:ℝ) ≤ A)]
  have hP2l : R * (A + c) ≤ P2 := by rw [hP2, hDe]; nlinarith
  have hRM : 0 < R * (A + c) := mul_pos hR0 (by linarith)
  have hP10 : 0 < Q1 := by nlinarith
  have hP20 : 0 < P2 := by linarith
  have hxT : 0 < x + T := by linarith
  have hxy : 0 < x + y := by linarith
  -- closed forms
  have hPe : recP κ c β T y A = (κ * D / (R * Q1 * P2)) * (y - T) := by
    unfold recP gateP
    rw [← hD, ← hR]
    have e1 : D / T * y + R * A = Q1 / T := by rw [hQ1]; field_simp
    have e2 : D / T * T + R * A = P2 := by rw [hP2]; field_simp
    rw [e1, e2]
    field_simp
    rw [hQ1, hP2]
    ring
  have hHe : gateH 1 x y T = (y - T) / ((x + T) * (x + y)) := by
    unfold gateH gateB gateK
    field_simp
    ring
  rw [hPe, hHe, abs_mul, abs_of_pos (by positivity : 0 < κ * D / (R * Q1 * P2)), abs_div,
    abs_of_pos (by positivity : 0 < (x + T) * (x + y)),
    show ε * (|y - T| / ((x + T) * (x + y))) = ε / ((x + T) * (x + y)) * |y - T| by ring]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hL1 : (x + T) * (x + y) ≤ 1.11 * T ^ 2 := by
    have h1 : x + T ≤ 1.05 * T := by linarith
    have h2 : x + y ≤ 1.051 * T := by linarith
    calc (x + T) * (x + y) ≤ (1.05 * T) * (1.051 * T) := mul_le_mul h1 h2 hxy.le (by positivity)
      _ = 1.10355 * T ^ 2 := by ring
      _ ≤ 1.11 * T ^ 2 := by gcongr; norm_num
  have hL2 : D ≤ 1.05 * T * (κ + c) := by
    rw [hDe]
    have := mul_le_mul_of_nonneg_right hR2 hc
    have := mul_le_mul_of_nonneg_right hT1 hκ.le
    linarith
  have hLHS : κ * D * ((x + T) * (x + y)) ≤ κ * (1.05 * T * (κ + c)) * (1.11 * T ^ 2) := by
    gcongr
  have hR3 : 0.857 * T ^ 3 ≤ R ^ 3 := by
    calc 0.857 * T ^ 3 ≤ 0.857375 * T ^ 3 := by gcongr; norm_num
      _ = (0.95 * T) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hR1 3
  have hMM : (a + c) ^ 2 ≤ (A + c) ^ 2 := pow_le_pow_left₀ hm.le hM 2
  have hAc : 0 < A + c := by linarith
  have hRHS : ε * (0.999 * 0.857 * T ^ 4 * (a + c) ^ 2) ≤ ε * (R * Q1 * P2) := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    have h1 : 0.857 * T ^ 3 * (a + c) ^ 2 ≤ R ^ 3 * (A + c) ^ 2 :=
      mul_le_mul hR3 hMM (by positivity) (by positivity)
    calc 0.999 * 0.857 * T ^ 4 * (a + c) ^ 2 = 0.999 * T * (0.857 * T ^ 3 * (a + c) ^ 2) := by ring
      _ ≤ 0.999 * T * (R ^ 3 * (A + c) ^ 2) := by gcongr
      _ = R * (0.999 * T * (R * (A + c))) * (R * (A + c)) := by ring
      _ ≤ R * Q1 * P2 := by gcongr
  calc κ * D * ((x + T) * (x + y)) ≤ κ * (1.05 * T * (κ + c)) * (1.11 * T ^ 2) := hLHS
    _ = 1.1655 * T ^ 3 * (κ * (κ + c)) := by ring
    _ ≤ 1.1655 * T ^ 3 * (T * ((a + c) ^ 2 * ε) / 128) := by gcongr; linarith
    _ = 1.1655 / 128 * (T ^ 4 * (a + c) ^ 2 * ε) := by ring
    _ ≤ 0.999 * 0.857 * (T ^ 4 * (a + c) ^ 2 * ε) := by gcongr; norm_num
    _ = ε * (0.999 * 0.857 * T ^ 4 * (a + c) ^ 2) := by ring
    _ ≤ ε * (R * Q1 * P2) := hRHS
