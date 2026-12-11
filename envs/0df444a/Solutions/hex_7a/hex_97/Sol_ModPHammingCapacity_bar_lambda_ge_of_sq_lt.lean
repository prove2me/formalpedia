-- Prove2me | solution 1 for ModPHammingCapacity.bar_lambda_ge_of_sq_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:35:22.860633+00:00
-- url     : https://prove2.me/submissions/b22d3037-c192-499a-9593-63d292a78eed

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ModPHammingCapacity

theorem zwNorm_mul (u v : Int × Int) : zwNorm (zwMul u v) = zwNorm u * zwNorm v := by
  simp only [zwNorm, zwMul]; ring

theorem zwNorm_pow11 (m : Nat) : zwNorm (zwPow (1, 1) m) = 1 := by
  induction m with
  | zero => decide
  | succ m ih => simp only [zwPow]; rw [zwNorm_mul, ih]; decide

theorem zwNorm_pow1m (k : Nat) : zwNorm (zwPow (1, -1) k) = 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [zwPow]; rw [zwNorm_mul, ih, pow_succ]; congr 1

theorem zw_assoc (a b c : Int × Int) : zwMul (zwMul a b) c = zwMul a (zwMul b c) := by
  simp only [zwMul, Prod.mk.injEq]; constructor <;> ring

theorem zw_tr_bound (z : Int × Int) : zwTrace z * zwTrace z ≤ 4 * zwNorm z := by
  simp only [zwTrace, zwNorm]; nlinarith [sq_nonneg z.2]

theorem lam_exact (n k : Nat) (hk1 : 1 ≤ k) :
    3 * barLambdaP3 n k = -(zwTrace (zwMul (zwPow (1, 1) (n - k)) (zwPow (1, -1) k))) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold barLambdaP3
  generalize hA : zwPow (1, 1) (n - (j + 1)) = A
  have : 3 ∣ zwTrace (zwMul A (zwPow (1, -1) (j + 1))) := by
    simp only [zwPow]
    rw [← zw_assoc]
    generalize zwMul A (zwPow (1, -1) j) = X
    obtain ⟨c, d⟩ := X
    exact ⟨c, by simp only [zwMul, zwTrace]; omega⟩
  obtain ⟨t, ht⟩ := this
  rw [ht]; omega

theorem lam_sq (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    9 * (barLambdaP3 n k * barLambdaP3 n k) ≤ 4 * ((3 ^ k : Nat) : Int) := by
  have h := lam_exact n k hk1
  have hb := zw_tr_bound (zwMul (zwPow (1, 1) (n - k)) (zwPow (1, -1) k))
  rw [zwNorm_mul, zwNorm_pow11, zwNorm_pow1m] at hb
  have e : 9 * (barLambdaP3 n k * barLambdaP3 n k) = (3 * barLambdaP3 n k) * (3 * barLambdaP3 n k) := by ring
  rw [e, h]
  push_cast
  nlinarith

theorem solution (n k : Nat) (M : Int) (hM : 0 ≤ M)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hlt : 4 * ((3 ^ k : Nat) : Int) ≤ 9 * (M * M)) :
    -M ≤ barLambdaP3 n k := by
  have h := Int.le_trans (lam_sq n k hk1 hkn) hlt
  by_contra hc
  have : M < -barLambdaP3 n k := by omega
  nlinarith
