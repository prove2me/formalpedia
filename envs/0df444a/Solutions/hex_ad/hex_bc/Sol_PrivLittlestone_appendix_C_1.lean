-- Prove2me | solution 1 for PrivLittlestone.appendix_C_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:59:12.019833+00:00
-- url     : https://prove2.me/submissions/c66467d8-a3fc-4799-b21c-53e97f22d6cd

import Mathlib
import Definitions.hex_0b.hex_00.Def_PrivLittlestone_bigLam
import Definitions.hex_08.hex_02.Def_PrivLittlestone_aP
import Definitions.hex_1e.hex_9a.Def_PrivLittlestone_oddceil

namespace PLC1Aux

theorem log3d (x1 x2 x3 y1 y2 y3 : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (k1 : 0 < y1) (k2 : 0 < y2) (k3 : 0 < y3) :
    Real.log (x1 * x2 * x3 / (y1 * y2 * y3)) =
      Real.log x1 + Real.log x2 + Real.log x3 - Real.log y1 - Real.log y2 - Real.log y3 := by
  rw [Real.log_div (mul_pos (mul_pos h1 h2) h3).ne' (mul_pos (mul_pos k1 k2) k3).ne',
    Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_mul (mul_pos k1 k2).ne' k3.ne', Real.log_mul k1.ne' k2.ne']
  ring

theorem log4 (x1 x2 x3 x4 y : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4)
    (hy : 0 < y) :
    Real.log (x1 * x2 * x3 * x4 / y) =
      Real.log x1 + Real.log x2 + Real.log x3 + Real.log x4 - Real.log y := by
  rw [Real.log_div (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne' hy.ne',
    Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne',
    Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']

theorem log6 (x1 x2 x3 x4 x5 x6 y : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4)
    (h5 : 0 < x5) (h6 : 0 < x6) (hy : 0 < y) :
    Real.log (x1 * x2 * x3 * x4 * x5 * x6 / y) =
      Real.log x1 + Real.log x2 + Real.log x3 + Real.log x4 + Real.log x5 + Real.log x6
        - Real.log y := by
  rw [Real.log_div (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h1 h2) h3) h4) h5) h6).ne' hy.ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos h1 h2) h3) h4) h5).ne' h6.ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne' h5.ne',
    Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne',
    Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']

end PLC1Aux

open PrivLittlestone

theorem solution (q T : ℕ) (ε δ β : ℝ) (hq : 1 ≤ q) (hT : 1 ≤ T) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2) :
    1 + Real.log 16 ≤ bigLam q T ε δ β ∧ (37 / 10 : ℝ) < bigLam q T ε δ β ∧
      ((⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℕ) : ℝ) ≤ 8192 * ((q : ℝ) + 1) * bigLam q T ε δ β ∧
      Real.log (bigLam q T ε δ β) ≤ bigLam q T ε δ β / Real.exp 1 ∧
      Real.log (8 * (⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℝ) * ((T : ℝ) + 1) / β) ≤
        Real.log 65536 + bigLam q T ε δ β - 1 + Real.log (bigLam q T ε δ β) ∧
      Real.log (8 * (⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℝ) * ((T : ℝ) + 1) / β) <
        5 * bigLam q T ε δ β ∧
      ((oddceil (18 * Real.log (8 * (⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℝ) *
          ((T : ℝ) + 1) / β)) : ℕ) : ℝ) ≤ 90 * bigLam q T ε δ β + 2 ∧
      90 * bigLam q T ε δ β + 2 ≤ 91 * bigLam q T ε δ β ∧
      Real.log (q : ℝ) ≤ bigLam q T ε δ β ∧
      1 ≤ ⌈Real.logb 2 (8 * (q : ℝ) * (⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℝ) / β)⌉₊ ∧
      ((⌈Real.logb 2 (8 * (q : ℝ) * (⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℝ) / β)⌉₊ : ℕ) : ℝ) ≤
        6 * bigLam q T ε δ β / Real.log 2 + 1 ∧
      6 * bigLam q T ε δ β / Real.log 2 + 1 ≤ 9 * bigLam q T ε δ β ∧
      ∀ (m : ℕ) (B L0 : ℝ), 1 ≤ m → (m : ℝ) ≤ 91 * bigLam q T ε δ β → 1 ≤ B →
        B ≤ 4 * ((q : ℝ) + 1) → L0 ≤ Real.log 2 + (q : ℝ) * Real.log (2 * ((q : ℝ) + 1)) →
        Real.log (m : ℝ) < 4 * bigLam q T ε δ β ∧
        etaP ⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ m ε δ < 1 / 4 ∧
        aP ⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ m T B ε δ = etaP ⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ m ε δ +
          Real.log (128 * B * (⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℝ) * (m : ℝ) * ((T : ℝ) + 1) / δ) ∧
        aP ⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ m T B ε δ ≤ 1 / 4 + Real.log (512 * 8192) + 2 * Real.log ((q : ℝ) + 1) +
          Real.log (bigLam q T ε δ β) + Real.log (m : ℝ) + Real.log ((T : ℝ) + 1) + Real.log (1 / δ) ∧
        aP ⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ m T B ε δ < 12 * bigLam q T ε δ β ∧
        L0 < 2 * (q : ℝ) * bigLam q T ε δ β ∧
        20 * (L0 + aP ⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ m T B ε δ * (q : ℝ) + 1) <
          ((⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℕ) : ℝ) ∧
        20 * (L0 + aP ⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ m T B ε δ * (q : ℝ) + 1) <
          20 * (14 * (q : ℝ) * bigLam q T ε δ β + 1) ∧
        20 * (14 * (q : ℝ) * bigLam q T ε δ β + 1) < 4096 * (q : ℝ) * bigLam q T ε δ β ∧
        4096 * (q : ℝ) * bigLam q T ε δ β ≤ ((⌈4096 * (q : ℝ) * bigLam q T ε δ β⌉₊ : ℕ) : ℝ) := by
  have l2lo := Real.log_two_gt_d9
  have l2hi := Real.log_two_lt_d9
  have ℓpos : 0 < Real.log 2 := by linarith
  have ehi := Real.exp_one_gt_d9
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hTt : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hQ1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by linarith
  have ha : Real.log 2 ≤ Real.log ((q : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hb : Real.log 2 ≤ Real.log ((T : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hlε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlδ : Real.log δ ≤ -Real.log 2 := by
    rw [← hhalf]; exact Real.log_le_log hδ hδ1
  have hlβ : Real.log β ≤ -Real.log 2 := by
    rw [← hhalf]; exact Real.log_le_log hβ hβ1
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h65536 : Real.log 65536 = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have h222 : Real.log (512 * 8192) = 22 * Real.log 2 := by
    rw [show (512 * 8192 : ℝ) = 2 ^ 22 by norm_num, Real.log_pow]; norm_num
  obtain ⟨Λ, hΛe⟩ : ∃ Λ : ℝ, bigLam q T ε δ β = Λ := ⟨_, rfl⟩
  rw [hΛe]
  have hΛ : Λ = 1 + Real.log ((q : ℝ) + 1) + Real.log ((T : ℝ) + 1) - Real.log ε - Real.log δ
      - Real.log β := by
    rw [← hΛe]
    unfold bigLam
    rw [PLC1Aux.log3d _ _ _ _ _ _ (Real.exp_pos 1) hQ1 hT1 hε hδ hβ, Real.log_exp]
  have hΛ37 : (37 / 10 : ℝ) < Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have c1 : 1 + Real.log 16 ≤ Λ := by rw [h16]; linarith
  have c4 : Real.log Λ ≤ Λ / Real.exp 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hΛ0 (Real.exp_pos 1))
    rw [Real.log_div hΛ0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    linarith
  have hlΛ : Real.log Λ ≤ 0.368 * Λ := by
    refine c4.trans ?_
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith [mul_nonneg hΛ0.le (show (0 : ℝ) ≤ Real.exp 1 - 2.718 by linarith)]
  have hQΛ : 1 ≤ (q : ℝ) * Λ := one_le_mul_of_one_le_of_one_le hQ (by linarith)
  obtain ⟨K, hKe⟩ : ∃ K : ℕ, ⌈4096 * (q : ℝ) * Λ⌉₊ = K := ⟨_, rfl⟩
  rw [hKe]
  have hKlo : 4096 * (q : ℝ) * Λ ≤ (K : ℝ) := by rw [← hKe]; exact Nat.le_ceil _
  have hKhi : (K : ℝ) < 4096 * (q : ℝ) * Λ + 1 := by
    rw [← hKe]; exact Nat.ceil_lt_add_one (by linarith)
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have c3 : (K : ℝ) ≤ 8192 * ((q : ℝ) + 1) * Λ := by linarith
  -- claim 5
  have hX5pos : 1 ≤ 8 * (K : ℝ) * ((T : ℝ) + 1) / β := by
    rw [le_div_iff₀ hβ]
    linarith [one_le_mul_of_one_le_of_one_le hK1 (show (1 : ℝ) ≤ (T : ℝ) + 1 by linarith)]
  have c5 : Real.log (8 * (K : ℝ) * ((T : ℝ) + 1) / β) ≤
      Real.log 65536 + Λ - 1 + Real.log Λ := by
    have hle : 8 * (K : ℝ) * ((T : ℝ) + 1) / β ≤ 65536 * ((q : ℝ) + 1) * Λ * ((T : ℝ) + 1) / β := by
      apply div_le_div_of_nonneg_right _ hβ.le
      linarith [mul_le_mul_of_nonneg_right c3 hT1.le]
    have h := Real.log_le_log (by linarith) hle
    rw [PLC1Aux.log4 _ _ _ _ _ (by norm_num) hQ1 hΛ0 hT1 hβ] at h
    linarith
  have c6 : Real.log (8 * (K : ℝ) * ((T : ℝ) + 1) / β) < 5 * Λ := by
    rw [h65536] at c5
    linarith
  have hX5 : 0 ≤ Real.log (8 * (K : ℝ) * ((T : ℝ) + 1) / β) := Real.log_nonneg hX5pos
  have c7 : ((oddceil (18 * Real.log (8 * (K : ℝ) * ((T : ℝ) + 1) / β)) : ℕ) : ℝ) ≤
      90 * Λ + 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 18 * Real.log (8 * (K : ℝ) * ((T : ℝ) + 1) / β)
      by linarith)
    unfold oddceil
    split_ifs
    · linarith
    · push_cast
      linarith
  have c8 : 90 * Λ + 2 ≤ 91 * Λ := by linarith
  have c9 : Real.log (q : ℝ) ≤ Λ := by
    have := Real.log_le_log (show (0 : ℝ) < q by linarith) (show (q : ℝ) ≤ q + 1 by linarith)
    linarith
  have hX11 : 1 < 8 * (q : ℝ) * (K : ℝ) / β := by
    rw [lt_div_iff₀ hβ]
    linarith [one_le_mul_of_one_le_of_one_le hQ hK1]
  have c10 : 1 ≤ ⌈Real.logb 2 (8 * (q : ℝ) * (K : ℝ) / β)⌉₊ :=
    Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) hX11)
  have hlog11 : Real.log (8 * (q : ℝ) * (K : ℝ) / β) ≤ 6 * Λ := by
    have hle : 8 * (q : ℝ) * (K : ℝ) / β ≤ 65536 * ((q : ℝ) + 1) * ((q : ℝ) + 1) * Λ / β := by
      apply div_le_div_of_nonneg_right _ hβ.le
      have := mul_le_mul (show (q : ℝ) ≤ q + 1 by linarith) c3 hK0.le hQ1.le
      linarith
    have h := Real.log_le_log (by linarith) hle
    rw [PLC1Aux.log4 _ _ _ _ _ (by norm_num) hQ1 hQ1 hΛ0 hβ, h65536] at h
    linarith
  have c11 : ((⌈Real.logb 2 (8 * (q : ℝ) * (K : ℝ) / β)⌉₊ : ℕ) : ℝ) ≤
      6 * Λ / Real.log 2 + 1 := by
    have h0 : 0 ≤ Real.logb 2 (8 * (q : ℝ) * (K : ℝ) / β) :=
      (Real.logb_pos (by norm_num) hX11).le
    have h1 := Nat.ceil_lt_add_one h0
    have h2 : Real.logb 2 (8 * (q : ℝ) * (K : ℝ) / β) ≤ 6 * Λ / Real.log 2 :=
      div_le_div_of_nonneg_right hlog11 ℓpos.le
    linarith
  have c12 : 6 * Λ / Real.log 2 + 1 ≤ 9 * Λ := by
    have : 6 * Λ / Real.log 2 ≤ 8.66 * Λ := by
      rw [div_le_iff₀ ℓpos]
      linarith [mul_nonneg hΛ0.le (show (0 : ℝ) ≤ Real.log 2 - 0.6931 by linarith)]
    linarith
  refine ⟨c1, hΛ37, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, ?_⟩
  intro m B L0 hm hmΛ hB1 hB4 hL0
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m := by linarith
  have hB0 : 0 < B := by linarith
  have d1' : Real.log (m : ℝ) ≤ 7 * Real.log 2 + Real.log Λ := by
    have h := Real.log_le_log hM0 hmΛ
    rw [Real.log_mul (by norm_num) hΛ0.ne'] at h
    have h91 : Real.log 91 ≤ Real.log 128 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have d1 : Real.log (m : ℝ) < 4 * Λ := by linarith
  have d2 : etaP K m ε δ < 1 / 4 := by
    unfold etaP epsS Ldelta
    have hL : 1 ≤ Real.log (4 / δ) := by
      have h8 : (8 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
      have := Real.log_le_log (by norm_num) h8
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this
      push_cast at this
      linarith
    have hKM : 1 ≤ (K : ℝ) * (m : ℝ) := one_le_mul_of_one_le_of_one_le hK1 hM
    have hKML : 1 ≤ (K : ℝ) * (m : ℝ) * Real.log (4 / δ) :=
      one_le_mul_of_one_le_of_one_le hKM hL
    have hs : 1 ≤ Real.sqrt (2 * (K : ℝ) * (m : ℝ) * Real.log (4 / δ)) := by
      rw [Real.one_le_sqrt]
      linarith
    have h8s : ε / (8 * Real.sqrt (2 * (K : ℝ) * (m : ℝ) * Real.log (4 / δ))) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have d3 : aP K m T B ε δ = etaP K m ε δ +
      Real.log (128 * B * (K : ℝ) * (m : ℝ) * ((T : ℝ) + 1) / δ) := by
    have : 8 * B / (δ / (16 * (K : ℝ) * (m : ℝ) * ((T : ℝ) + 1))) =
        128 * B * (K : ℝ) * (m : ℝ) * ((T : ℝ) + 1) / δ := by
      rw [div_div_eq_mul_div]; ring
    unfold aP tauP
    rw [this]
  have h1δ : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hXd : 0 < 128 * B * (K : ℝ) * (m : ℝ) * ((T : ℝ) + 1) / δ := by positivity
  have d4 : aP K m T B ε δ ≤ 1 / 4 + Real.log (512 * 8192) + 2 * Real.log ((q : ℝ) + 1) +
      Real.log Λ + Real.log (m : ℝ) + Real.log ((T : ℝ) + 1) + Real.log (1 / δ) := by
    have hle : 128 * B * (K : ℝ) * (m : ℝ) * ((T : ℝ) + 1) / δ ≤
        (512 * 8192) * ((q : ℝ) + 1) * ((q : ℝ) + 1) * Λ * (m : ℝ) * ((T : ℝ) + 1) / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      have h1 := mul_le_mul hB4 c3 hK0.le (by linarith : (0 : ℝ) ≤ 4 * ((q : ℝ) + 1))
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hM0.le hT1.le)
      linarith
    have h := Real.log_le_log hXd hle
    rw [PLC1Aux.log6 _ _ _ _ _ _ _ (by norm_num) hQ1 hQ1 hΛ0 hM0 hT1 hδ] at h
    rw [d3, h1δ]
    linarith
  have d5 : aP K m T B ε δ < 12 * Λ := by
    rw [h222, h1δ] at d4
    linarith
  have d6 : L0 < 2 * (q : ℝ) * Λ := by
    have hl : Real.log (2 * ((q : ℝ) + 1)) = Real.log 2 + Real.log ((q : ℝ) + 1) :=
      Real.log_mul (by norm_num) hQ1.ne'
    rw [hl] at hL0
    have h1 := mul_le_mul_of_nonneg_left
      (show Real.log 2 + Real.log ((q : ℝ) + 1) ≤ Λ - 1 - 2 * Real.log 2 by linarith)
      (show (0 : ℝ) ≤ q by linarith)
    have h2 : Real.log 2 ≤ (q : ℝ) * Real.log 2 := le_mul_of_one_le_left ℓpos.le hQ
    linarith
  have d8 : 20 * (L0 + aP K m T B ε δ * (q : ℝ) + 1) < 20 * (14 * (q : ℝ) * Λ + 1) := by
    have := mul_lt_mul_of_pos_right d5 (show (0 : ℝ) < q by linarith)
    linarith
  have d9 : 20 * (14 * (q : ℝ) * Λ + 1) < 4096 * (q : ℝ) * Λ := by linarith
  exact ⟨d1, d2, d3, d4, d5, d6, by linarith, d8, d9, hKlo⟩
