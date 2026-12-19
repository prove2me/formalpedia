-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2_algorithm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:10:03.519258+00:00
-- url     : https://prove2.me/submissions/1af54db1-a895-4d62-adca-08aeabf0182b

import Theorems.hex_22.hex_e0.Thm_CPT2_bits_main
import Theorems.hex_7b.hex_21.Thm_CPT2_core_correct
import Theorems.hex_dd.hex_f3.Thm_CPT2_core_pt

open CarbonPricingTraffic

theorem solution :
    ∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∀ q : ℚ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B}
            (q : ℝ) →
          alg (D.encodeWithBudget B) = encRat q := by
  obtain ⟨parse, hparse, hbits⟩ := CPT2.bits_main
  refine ⟨fun bits => encRat (CPT2.core (parse bits)), hbits CPT2.core CPT2.core_pt, ?_⟩
  intro D B hD hB hfeas q hq
  show encRat (CPT2.core (parse (D.encodeWithBudget B))) = encRat q
  rw [hparse, CPT2.core_correct D B hD hB hfeas q hq]
