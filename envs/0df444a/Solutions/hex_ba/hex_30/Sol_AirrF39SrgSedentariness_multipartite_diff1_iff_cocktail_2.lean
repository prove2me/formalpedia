-- Prove2me | solution 2 for AirrF39SrgSedentariness.multipartite_diff1_iff_cocktail
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:34:17.652252+00:00
-- url     : https://prove2.me/submissions/0d94e386-7d3d-4e1f-af12-fae21f0f8109

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (t m : Nat) (ht : t ≥ 2) (hm : m ≥ 2) :
    t * (m - 1) = (t - 1) + 1 ↔ m = 2 := by
  refine ⟨fun h => ?_, fun hm2 => by rw [hm2]; omega⟩
  have h1 : t * (m - 1) = t * 1 := by omega
  have h2 : m - 1 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : t > 0) h1
  omega
