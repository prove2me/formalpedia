-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.deligne_strict_ordering_and_1x1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:37:40.008029+00:00
-- url     : https://prove2.me/submissions/deb9f7a5-67de-4bc3-8e28-53feb733e750

import Mathlib

theorem solution (hv : Int) (hhv : hv ≥ 6) :
    let Vnum := 2 * hv * (5 * hv - 6)
    let lam0N := (hv - 3) * Vnum + 4 * (hv + 6)
    3 * lam0N < 7 * (hv - 3) * Vnum ∧
    7 * (hv - 3) * (hv + 6) < 3 * ((5 * hv - 19) * (hv + 6) + 96) ∧
    (5 * hv - 19) * (hv + 6) + 96 < (5 * hv - 3) * (hv + 6) ∧
    lam0N < (5 * hv - 11) * Vnum := by
  intro Vnum lam0N
  obtain ⟨m, rfl⟩ : ∃ m : Int, hv = m + 6 := ⟨hv - 6, by ring⟩
  have hm : 0 ≤ m := by omega
  simp only [Vnum, lam0N]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4]
