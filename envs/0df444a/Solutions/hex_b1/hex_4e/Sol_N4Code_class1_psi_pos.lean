-- Prove2me | solution 1 for N4Code.class1_psi_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:13:16.601214+00:00
-- url     : https://prove2.me/submissions/f51c4095-15d9-4c7c-a1b2-2c42e19ce672

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_32.hex_43.Thm_N4Code_alpha5_cumulative_eq_threshold
import Theorems.hex_da.hex_46.Thm_N4Code_alpha5_threshold_eq_W5Sum
import Theorems.hex_0b.hex_c2.Thm_N4Code_alpha3_cumulative_ge_threshold_B
import Theorems.hex_fc.hex_5b.Thm_N4Code_alpha3_threshold_eq_W3Sum
import Theorems.hex_b0.hex_a7.Thm_N4Code_W3Sum_eq_W3primeSum
import Theorems.hex_c6.hex_4d.Thm_N4Code_W5Sum_le_W3primeSum
import Theorems.hex_ee.hex_e1.Thm_N4Code_W3primeSumWide_strict

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (hn : 1 ≤ n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hpos : 0 < count C 3) (hlt : count C 3 < count C 6)
    (h6 : 2 ≤ count C 6) :
    Psi C t n > 0 := by
  have h5 : (∑ i ∈ Finset.Icc 0 (n - 1), alpha5 C t i) = W5Sum C n := by
    rw [alpha5_cumulative_eq_threshold C t n hn htypes h1 hcol]
    exact alpha5_threshold_eq_W5Sum C n hn hpar35 hpar36 htotal h1 h35
  have hdom : W5Sum C n ≤ W3primeSum C n := W5Sum_le_W3primeSum C n hpar36 h36 hpos
  have hstrict : W3primeSum C n < W3primeSumWide C n := by
    apply W3primeSumWide_strict C n hpar36 hpar35 hpar53 h36 h35 hlt h6
    omega
  have hα3 : W3primeSumWide C n ≤ ∑ i ∈ Finset.Icc 1 n, alpha3 C t i := by
    calc
      W3primeSumWide C n = W3Sum C n := (W3Sum_eq_W3primeSum C n hpar36 hpar35 hpar53 h36 h35).symm
      _ = (∑ w3 ∈ Finset.Icc 0 (count C 3),
          ∑ w5 ∈ Finset.Icc 0 (count C 5),
            ∑ w6 ∈ Finset.Icc 0 (count C 6),
              if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 n then
                Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
                  Nat.choose (count C 6) w6
              else 0) := (alpha3_threshold_eq_W3Sum C n hpar53 h35 htotal h1).symm
      _ ≤ ∑ i ∈ Finset.Icc 1 n, alpha3 C t i := alpha3_cumulative_ge_threshold_B C t n htypes h1 hcol
  have hchain : (∑ i ∈ Finset.Icc 0 (n - 1), alpha5 C t i) < ∑ i ∈ Finset.Icc 1 n, alpha3 C t i := by
    rw [h5]
    exact lt_of_le_of_lt hdom (lt_of_lt_of_le hstrict hα3)
  unfold Psi
  exact sub_pos.mpr (by exact_mod_cast hchain)
end N4Code
