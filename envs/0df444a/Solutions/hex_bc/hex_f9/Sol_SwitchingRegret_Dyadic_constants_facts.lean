-- Prove2me | solution 1 for SwitchingRegret.Dyadic.constants_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:46.827751+00:00
-- url     : https://prove2.me/submissions/30069c4f-b403-4f1c-a557-49ed6321d38e

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.AlgC

lemma log_gt_one {T : ℕ} (hT : 3 ≤ T) : 1 < Real.log T := by
  have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma L_ge_of {T : ℕ} (m : ℕ) (h : ((m : ℝ) - 1) < 8 * Real.log T) : m ≤ L T := by
  unfold L
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  · have : m - 1 < ⌈8 * Real.log T⌉₊ := by
      rw [Nat.lt_ceil]
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm]; simp
      rw [this]; exact h
    omega

lemma log_le_of_pow {V : ℝ} (hV : 0 < V) (m : ℕ) (hVm : V ≤ (2.7182818283 : ℝ) ^ m) :
    Real.log V ≤ m := by
  rw [Real.log_le_iff_le_exp hV, ← Real.exp_one_pow]
  refine hVm.trans ?_
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m

end SwitchingRegret.Dyadic.AlgC

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.AlgC

theorem solution {K T : ℕ} (hK : 2 ≤ K) (hT : K < T) :
    1 < Real.log T ∧ 8 * Real.log T ≤ (L T : ℝ) ∧ (L T : ℝ) < 8 * Real.log T + 1 ∧ 9 ≤ L T ∧
      2 * ((Nat.log 2 T : ℝ) + 1) ≤ 5 * Real.log T ∧
      (∀ j, 0 < eta K T j) ∧ (∀ j, 1 ≤ j → eta K T 1 ≤ eta K T j) ∧
      (∀ j, 1 ≤ j → eta K T (j + 1) = 2 * eta K T j) ∧
      (K : ℝ) * T * eta K T 1 = (L T : ℝ) * Real.sqrt ((K : ℝ) * T) ∧
      Real.log (6 * (K : ℝ) ^ 2 * (T : ℝ) ^ 4 * (T + 1)) ≤ (L T : ℝ) := by
  have hT3 : 3 ≤ T := by omega
  have hlog1 := log_gt_one hT3
  have hTpos : (0 : ℝ) < T := by positivity
  have hK2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hLge : 8 * Real.log T ≤ (L T : ℝ) := Nat.le_ceil _
  have hLlt : (L T : ℝ) < 8 * Real.log T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL9 : 9 ≤ L T := L_ge_of 9 (by push_cast; linarith)
  have hL9' : (9:ℝ) ≤ L T := by exact_mod_cast hL9
  have hLpos : (0 : ℝ) < L T := by linarith
  have hsq : 0 < Real.sqrt ((K * T : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; positivity)
  refine ⟨hlog1, hLge, hLlt, hL9, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nat.log bound
    have hn : (2 : ℝ) ^ (Nat.log 2 T) ≤ T := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hn' : (Nat.log 2 T : ℝ) * Real.log 2 ≤ Real.log T := by
      have := Real.log_le_log (by positivity) hn
      rwa [Real.log_pow] at this
    have hl2 := Real.log_two_gt_d9
    have hn0 : (0 : ℝ) ≤ Nat.log 2 T := by positivity
    nlinarith
  · intro j
    unfold eta
    positivity
  · intro j hj
    unfold eta
    apply div_le_div_of_nonneg_right _ hsq.le
    apply mul_le_mul_of_nonneg_right _ hLpos.le
    exact one_le_pow₀ (by norm_num) |>.trans' (by simp)
  · intro j hj
    unfold eta
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]; ring
  · unfold eta
    simp only [Nat.sub_self, pow_zero, one_mul]
    push_cast
    have hs : Real.sqrt ((K : ℝ) * T) ^ 2 = (K : ℝ) * T := Real.sq_sqrt (by positivity)
    have hs0 : 0 < Real.sqrt ((K : ℝ) * T) := Real.sqrt_pos.mpr (by positivity)
    field_simp
    nlinarith [hs]
  · -- the log bound
    have hVpos : (0 : ℝ) < 6 * (K : ℝ) ^ 2 * (T : ℝ) ^ 4 * (T + 1) := by positivity
    by_cases h7 : 7 ≤ T
    · have hnat : 6 * K ^ 2 * T ^ 4 * (T + 1) ≤ T ^ 8 := by
        have hKT : K ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hT.le 2
        have h6 : 6 * (T + 1) ≤ T ^ 2 := by nlinarith
        calc 6 * K ^ 2 * T ^ 4 * (T + 1) = K ^ 2 * T ^ 4 * (6 * (T + 1)) := by ring
          _ ≤ T ^ 2 * T ^ 4 * T ^ 2 := by gcongr
          _ = T ^ 8 := by ring
      have hreal : 6 * (K : ℝ) ^ 2 * (T : ℝ) ^ 4 * (T + 1) ≤ (T : ℝ) ^ 8 := by exact_mod_cast hnat
      calc Real.log (6 * (K : ℝ) ^ 2 * (T : ℝ) ^ 4 * (T + 1)) ≤ Real.log ((T : ℝ) ^ 8) :=
            Real.log_le_log hVpos hreal
        _ = 8 * Real.log T := by rw [Real.log_pow]; push_cast; ring
        _ ≤ L T := hLge
    · have hT6 : T ≤ 6 := by omega
      interval_cases T
      · -- T = 3
        have hm : (9 : ℝ) ≤ L 3 := by exact_mod_cast hL9
        interval_cases K
        refine (log_le_of_pow hVpos 9 (by norm_num)).trans (by exact_mod_cast hm)
      · -- T = 4, need L ≥ 12
        have hl : Real.log (4 : ℕ) = 2 * Real.log 2 := by
          rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have hm : 12 ≤ L 4 := L_ge_of 12 (by rw [hl]; have := Real.log_two_gt_d9; push_cast; linarith)
        have hm' : (12 : ℝ) ≤ L 4 := by exact_mod_cast hm
        interval_cases K <;>
          exact (log_le_of_pow hVpos 12 (by norm_num)).trans (by exact_mod_cast hm')
      · -- T = 5, need L ≥ 13 i.e. log 5 > 3/2
        have h5 : (3 : ℝ) / 2 < Real.log (5 : ℕ) := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          have h3 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
          have he := Real.exp_one_lt_d9
          have hpos := Real.exp_pos (3 / 2)
          have : Real.exp 1 ^ 3 < 25 := by
            have h0 : 0 < Real.exp 1 := Real.exp_pos 1
            calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
              _ < 25 := by norm_num
          push_cast
          nlinarith
        have hm : 13 ≤ L 5 := L_ge_of 13 (by push_cast; linarith)
        have hm' : (13 : ℝ) ≤ L 5 := by exact_mod_cast hm
        interval_cases K <;>
          exact (log_le_of_pow hVpos 13 (by norm_num)).trans (by exact_mod_cast hm')
      · -- T = 6, need L ≥ 15 i.e. log 6 > 7/4
        have h6 : (7 : ℝ) / 4 < Real.log (6 : ℕ) := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          have h3 : Real.exp (7 / 4) ^ 4 = Real.exp 1 ^ 7 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
          have hpos := Real.exp_pos (7 / 4)
          have : Real.exp 1 ^ 7 < 1296 := by
            have h0 : 0 < Real.exp 1 := Real.exp_pos 1
            calc Real.exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 := by gcongr; exact Real.exp_one_lt_d9
              _ < 1296 := by norm_num
          push_cast
          by_contra hc
          push Not at hc
          have : Real.exp (7 / 4) ^ 4 ≥ 6 ^ 4 := by gcongr
          nlinarith
        have hm : 15 ≤ L 6 := L_ge_of 15 (by push_cast; linarith)
        have hm' : (15 : ℝ) ≤ L 6 := by exact_mod_cast hm
        interval_cases K <;>
          exact (log_le_of_pow hVpos 15 (by norm_num)).trans (by exact_mod_cast hm')
