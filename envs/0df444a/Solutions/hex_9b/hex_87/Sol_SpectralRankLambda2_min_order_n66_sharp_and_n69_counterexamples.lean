-- Prove2me | solution 1 for SpectralRankLambda2.min_order_n66_sharp_and_n69_counterexamples
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:14:09.842252+00:00
-- url     : https://prove2.me/submissions/c0f198dc-7c21-4e19-895b-76b5409f1e6f

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem solution :
    (∀ n : Nat, n ≤ 65 → n - 1 ≤ 4 * 16) ∧
    (17 + 16 + 1 + 16 + 16 = 66 ∧
     17 * 16 + 16 * 1 + 1 * 16 + 16 * 16 = 560 ∧
     17 * 16 * 16 * 16 + 1 * 16 * 16 * (17 + 16) = 78080 ∧
     256 * 256 + 78080 = 560 * 256 + 256 ∧
     2 * 256 < 560) ∧
    (17 + 17 + 1 + 17 + 17 = 69 ∧
     17 * 17 + 17 * 1 + 1 * 17 + 17 * 17 = 612 ∧
     17 * 17 * 17 * 17 + 1 * 17 * 17 * (17 + 17) = 93347 ∧
     289 + 323 = 612 ∧ 289 * 323 = 93347) ∧
    (34 + 17 + 17 + 34 = 102 ∧
     34 * 17 + 17 * 17 + 17 * 34 = 1445 ∧
     34 * 17 * 17 * 34 = 334084 ∧
     289 + 1156 = 1445 ∧ 289 * 1156 = 334084) := by
  refine ⟨by intro n hn; omega, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, by omega⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
