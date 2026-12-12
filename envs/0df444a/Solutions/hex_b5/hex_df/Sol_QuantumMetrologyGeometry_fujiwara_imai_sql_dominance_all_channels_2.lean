-- Prove2me | solution 2 for QuantumMetrologyGeometry.fujiwara_imai_sql_dominance_all_channels
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:31:29.943896+00:00
-- url     : https://prove2.me/submissions/1c43b937-0242-40e7-8ad5-d4f6572ad90d

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution
    (N a b : Int) (hN : 1 ≤ N) (ha : 0 < a) (hab : a < b) :
    N * N * (b - a) * a < N * (b - a) * (b + (N - 1) * a) ∧
    N * N * (a * a) * (b * b - a * a) < N * (a * a) * (b * b + (N - 1) * (b * b - a * a)) ∧
    N * (b - a) * (b + 2 * a) < b * (b + a) + (N - 1) * (b - a) * (b + 2 * a) ∧
    4 * N * N * (b - a) * a < 4 * N * (b - a) * (4 * b + (N - 4) * a) := by
  have hba : 0 < b - a := by linarith
  have hb : 0 < b := by linarith
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by ring⟩
  have hM : 0 ≤ M := by linarith
  have h1 : 0 < (b - a) * a := mul_pos hba ha
  have h2 : 0 < a * a * (b - a) * (b + a) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 < (M+1) * ((b - a) * a * (b - a)) := by positivity
    nlinarith
  · have : 0 < (M+1) * (a*a) * ((b - a) * (b + a)) := by positivity
    nlinarith [mul_pos (mul_pos ha ha) (mul_pos hba hba)]
  · nlinarith [mul_pos hba hb, mul_pos hba ha, mul_pos hba hba, mul_nonneg hM (mul_pos hba hba).le, mul_nonneg hM (mul_pos hba ha).le]
  · have : 0 < (M+1) * ((b - a) * (b - a)) := by positivity
    nlinarith [mul_pos hba hb, mul_nonneg hM (mul_pos hba hb).le, mul_nonneg hM (mul_pos hba ha).le, mul_pos hba ha]
