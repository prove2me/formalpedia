-- Prove2me | solution 1 for N4Code.class1_alpha3_cum_ge_alpha5_threshold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:52:04.939243+00:00
-- url     : https://prove2.me/submissions/9e28da97-f247-421a-83b8-8c396acfa8d8

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_91.hex_df.Thm_N4Code_alpha5_c3zero_le_eq5
import Theorems.hex_d4.hex_97.Thm_N4Code_class1_alpha3_cum_ge_a3xs
import Theorems.hex_94.hex_4f.Thm_N4Code_class1_eq5_le_a3xs

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1))
    (hd : (n + 1) / 2 ≤ d) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥ alpha5 C t ((n - 1) / 2) := by
  calc
    alpha5 C t ((n - 1) / 2) ≤
        ∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if count C 6 + 2 ≤ 2 * w6 ∧ 2 * w1 + 2 * w6 ≤ count C 1 + count C 6 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
              Nat.choose (count C 6) w6
          else 0 :=
          alpha5_c3zero_le_eq5 C t htypes hcol h3 hpar35 hpar36 hpar53 htotal hodd1
    _ ≤ ∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if count C 6 ≤ 2 * w6 ∧ 2 * w1 + count C 6 ≤ 2 * w6 + count C 1 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) (count C 5 / 2) *
              Nat.choose (count C 6) w6
          else 0 :=
          class1_eq5_le_a3xs C
    _ ≤ ∑ i ∈ Finset.Icc 1 d, alpha3 C t i :=
          class1_alpha3_cum_ge_a3xs C t d htypes hcol h3 hpar35 hpar36 hpar53 htotal hodd1 hd
end N4Code
