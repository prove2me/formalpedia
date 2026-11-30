-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_epoch_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:31:06.892375+00:00
-- url     : https://prove2.me/submissions/c32908cd-b8e2-42f0-bb50-1beeba57e9b7

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.HCount
open MinimaxAltRegret.Main

lemma start_succ (k : ℕ) : diskStart (k+1) = diskStart k + diskLen k + 1 := by
  simp [diskStart, Finset.sum_range_succ]; ring

lemma inv_prob (k : ℕ) : 1 / (2 * diskProb k) = 4 * (4096 : ℝ) ^ k + 1 / 2 := by
  have hpos : (0 : ℝ) < 4096 ^ k := by positivity
  unfold diskProb diskDelta diskScale
  rw [one_div_pow]
  field_simp
  ring

lemma len_eq (k : ℕ) : diskLen k = 4 * 4096 ^ k := by
  unfold diskLen
  rw [inv_prob, Nat.floor_eq_iff (by positivity)]
  push_cast
  constructor <;> linarith

lemma start_le (n : ℕ) : diskStart (n+1) ≤ 6 * 4096 ^ n := by
  induction n with
  | zero => rw [start_succ, len_eq]; simp [diskStart]
  | succ n ih =>
    rw [start_succ, len_eq, pow_succ]
    have : 1 ≤ 4096 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma start_one : diskStart 1 = 5 := by
  rw [start_succ, len_eq]; simp [diskStart]

end MinimaxAltRegret.Main.HCount

open MinimaxAltRegret.Main MinimaxAltRegret.Main.HCount in
theorem solution (T : ℕ) (hT : 5 ≤ T) :
    diskStart (diskEpochs T) ≤ T ∧
      diskConstant * Real.log (T : ℝ) ≤ (diskEpochs T : ℝ) / 80 := by
  set J := diskEpochs T with hJdef
  have hspec : diskStart J ≤ T := by
    have := Nat.findGreatest_spec (P := fun J => diskStart J ≤ T) (m := 0) (Nat.zero_le T)
      (by simp [diskStart])
    exact this
  have hJ1 : 1 ≤ J := Nat.le_findGreatest (by omega) (by rw [start_one]; exact hT)
  refine ⟨hspec, ?_⟩
  -- T ≤ 65536 ^ J
  have hTle : T ≤ 65536 ^ J := by
    have h16 : 6 * 4096 ^ J ≤ 65536 ^ J := by
      have e : (65536 : ℕ) ^ J = 16 ^ J * 4096 ^ J := by
        rw [← mul_pow]; norm_num
      rw [e]
      have : 16 ≤ 16 ^ J := by
        calc 16 = 16 ^ 1 := by norm_num
          _ ≤ 16 ^ J := Nat.pow_le_pow_right (by norm_num) hJ1
      nlinarith [Nat.one_le_pow J 4096 (by norm_num)]
    by_cases hJT : J + 1 ≤ T
    · have hlt : ¬ diskStart (J+1) ≤ T :=
        Nat.findGreatest_is_greatest (P := fun J => diskStart J ≤ T) (Nat.lt_succ_self J) hJT
      have := start_le J
      omega
    · have hJeq : J = T := by
        have : J ≤ T := Nat.findGreatest_le T
        omega
      rw [hJeq]
      have := Nat.lt_pow_self (n := T) (a := 65536) (by norm_num)
      omega
  have hlog65 : 0 < Real.log 65536 := Real.log_pos (by norm_num)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlogT : Real.log T ≤ J * Real.log 65536 := by
    rw [← Real.log_pow]
    apply Real.log_le_log hTpos
    exact_mod_cast hTle
  unfold diskConstant
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
