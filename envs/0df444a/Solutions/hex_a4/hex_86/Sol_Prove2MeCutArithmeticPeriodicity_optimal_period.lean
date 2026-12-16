-- Prove2me | solution 1 for Prove2MeCutArithmeticPeriodicity.optimal_period
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T22:04:46.419486+00:00
-- url     : https://prove2.me/submissions/6670983d-5876-4e79-baf6-bcb8c037de3f

import Definitions.hex_e2.hex_4b.Def_Prove2MeCutArithmeticPeriodicity
import Mathlib

namespace CAPSol

open Prove2MeCutArithmeticPeriodicity

/-- The periodic table of the sequence from pile `7` on. -/
def T : ℕ → ℕ
  | 0 => 3 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7
  | 6 => 8 | 7 => 9 | 8 => 7 | 9 => 11 | 10 => 9 | 11 => 8 | _ => 0

theorem table (r : ℕ) (hr : r < 12) : [3,2,4,5,6,7,8,9,7,11,9,8][r]! = T r := by
  interval_cases r <;> rfl

theorem seqF (k r : ℕ) : Prove2MeCutArithmeticPeriodicity.sequence (7 + 12 * k + r) = 8 * (k + r / 12) + T (r % 12) := by
  unfold Prove2MeCutArithmeticPeriodicity.sequence
  rw [if_neg (by omega)]
  have h1 : (7 + 12 * k + r - 7) / 12 = k + r / 12 := by omega
  have h2 : (7 + 12 * k + r - 7) % 12 = r % 12 := by omega
  rw [h1, h2, table _ (Nat.mod_lt _ (by norm_num))]

end CAPSol

theorem solution :
    Prove2MeCutArithmeticPeriodicity.ArithmeticFrom Prove2MeCutArithmeticPeriodicity.sequence 7 12 8 ∧
    (∀ start p s : ℕ, 0 < p →
      Prove2MeCutArithmeticPeriodicity.ArithmeticFrom Prove2MeCutArithmeticPeriodicity.sequence start p s →
      12 ≤ p) ∧
    (∀ start s : ℕ, 1 ≤ start →
      Prove2MeCutArithmeticPeriodicity.ArithmeticFrom Prove2MeCutArithmeticPeriodicity.sequence start 12 s →
      7 ≤ start ∧ s = 8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, r, rfl⟩ : ∃ k r, n = 7 + 12 * k + r := ⟨(n - 7) / 12, (n - 7) % 12, by omega⟩
    rw [show 7 + 12 * k + r + 12 = 7 + 12 * (k + 1) + r by ring, CAPSol.seqF, CAPSol.seqF]
    ring
  · intro start p s hp H
    by_contra hlt
    push Not at hlt
    have e : ∀ r, 8 * ((start + 1) + (r + p) / 12) + CAPSol.T ((r + p) % 12) =
        8 * ((start + 1) + r / 12) + CAPSol.T (r % 12) + s := by
      intro r
      have := H (7 + 12 * (start + 1) + r) (by omega)
      rwa [show 7 + 12 * (start + 1) + r + p = 7 + 12 * (start + 1) + (r + p) by ring,
        CAPSol.seqF, CAPSol.seqF] at this
    interval_cases p <;> first
      | (have a := e 0; have b := e 1; simp [CAPSol.T] at a b; omega)
      | (have a := e 0; have b := e 2; simp [CAPSol.T] at a b; omega)
  · intro start s _ H
    have h8 : s = 8 := by
      have := H (7 + 12 * start + 0) (by omega)
      rw [show 7 + 12 * start + 0 + 12 = 7 + 12 * (start + 1) + 0 by ring, CAPSol.seqF,
        CAPSol.seqF] at this
      simp [CAPSol.T] at this
      omega
    refine ⟨?_, h8⟩
    by_contra hlt
    push Not at hlt
    have h6 := H 6 (by omega)
    have a : Prove2MeCutArithmeticPeriodicity.sequence 18 = 8 := by decide
    have b : Prove2MeCutArithmeticPeriodicity.sequence 6 = 4 := by decide
    rw [show 6 + 12 = 18 by rfl, a, b] at h6
    omega
