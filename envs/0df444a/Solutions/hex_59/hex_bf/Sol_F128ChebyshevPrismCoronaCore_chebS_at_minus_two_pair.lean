-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.chebS_at_minus_two_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:22:56.042344+00:00
-- url     : https://prove2.me/submissions/2eaf30bf-db1e-4aaa-a8c3-df69d403bedd

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (k : Nat) :
    (chebS (-2) k = if k % 2 = 0 then (k : Int) + 1 else -((k : Int) + 1)) ∧
    (chebS (-2) (k + 1) = if (k + 1) % 2 = 0 then (k : Int) + 2 else -((k : Int) + 2)) := by
  induction k with
  | zero =>
    constructor <;> decide
  | succ m ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    simp only [chebS]
    rw [h1, h0]
    by_cases hp : m % 2 = 0
    · have hp1 : (m + 1) % 2 ≠ 0 := by omega
      have hp2 : (m + 2) % 2 = 0 := by omega
      simp [hp, hp1, hp2]
      omega
    · have hp1 : (m + 1) % 2 = 0 := by omega
      have hp2 : (m + 2) % 2 ≠ 0 := by omega
      simp [hp, hp1, hp2]
      omega
