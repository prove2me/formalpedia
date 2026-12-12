-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.deligne_strict_ordering_and_1x1_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:31:55.323654+00:00
-- url     : https://prove2.me/submissions/05862f5a-bee1-4b28-acf6-706b60747b23

import Theorems.hex_13.hex_af.Thm_CartanKillingDeligneQuantumRicci_sq_nonneg_int

open CartanKillingDeligneQuantumRicci

theorem solution (hv : Int) (hhv : hv ≥ 6) :
    let Vnum := 2 * hv * (5 * hv - 6)
    let lam0N := (hv - 3) * Vnum + 4 * (hv + 6)
    3 * lam0N < 7 * (hv - 3) * Vnum ∧
    7 * (hv - 3) * (hv + 6) < 3 * ((5 * hv - 19) * (hv + 6) + 96) ∧
    (5 * hv - 19) * (hv + 6) + 96 < (5 * hv - 3) * (hv + 6) ∧
    lam0N < (5 * hv - 11) * Vnum := by
  dsimp only
  have hm : hv - 6 ≥ 0 := by omega
  let m := hv - 6
  have hhv_eq : hv = m + 6 := by omega
  have hm2 : m * m ≥ 0 := sq_nonneg_int m
  have hm3 : m * m * m ≥ 0 := Int.mul_nonneg hm2 hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : 7 * (hv - 3) * (2 * hv * (5 * hv - 6)) - 3 * ((hv - 3) * (2 * hv * (5 * hv - 6)) + 4 * (hv + 6))
        = 40 * (m * m * m) + 552 * (m * m) + 2436 * m + 3312 := by
      rw [hhv_eq]; grind
    omega
  · have hd : 3 * ((5 * hv - 19) * (hv + 6) + 96) - 7 * (hv - 3) * (hv + 6)
        = 8 * (m * m) + 108 * m + 432 := by
      rw [hhv_eq]; grind
    omega
  · have hd : (5 * hv - 3) * (hv + 6) - ((5 * hv - 19) * (hv + 6) + 96)
        = 16 * m + 96 := by
      rw [hhv_eq]; grind
    omega
  · have hd : (5 * hv - 11) * (2 * hv * (5 * hv - 6)) - ((hv - 3) * (2 * hv * (5 * hv - 6)) + 4 * (hv + 6))
        = 40 * (m * m * m) + 592 * (m * m) + 2876 * m + 4560 := by
      rw [hhv_eq]; grind
    omega
