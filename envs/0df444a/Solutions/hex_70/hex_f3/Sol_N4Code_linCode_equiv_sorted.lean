-- Prove2me | solution 1 for N4Code.linCode_equiv_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:43:04.514391+00:00
-- url     : https://prove2.me/submissions/46a6f072-dc7d-49b2-ad34-f5584f91d2a1

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_3f.hex_cf.Thm_N4Code_pairwiseMin_equiv
import Theorems.hex_93.hex_af.Thm_N4Code_pairwiseMax_equiv
import Theorems.hex_81.hex_2a.Thm_N4Code_linCode_pairwiseMin
import Theorems.hex_a6.hex_73.Thm_N4Code_linCode_pairwiseMax

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n a b c A B C : ℕ} (hsum1 : a + b + c = n) (hsum2 : A + B + C = n)
    (h : Equivalent (linCode a b c hsum1) (linCode A B C hsum2)) :
    max a (max b c) = max A (max B C) ∧ min a (min b c) = min A (min B C) ∧
      (a + b + c - max a (max b c) - min a (min b c)) =
        (A + B + C - max A (max B C) - min A (min B C)) := by
  have hminpm : pairwiseMin (linCode a b c hsum1) = pairwiseMin (linCode A B C hsum2) :=
    pairwiseMin_equiv h
  rw [linCode_pairwiseMin hsum1, linCode_pairwiseMin hsum2] at hminpm
  have hmaxpm : pairwiseMax (linCode a b c hsum1) = pairwiseMax (linCode A B C hsum2) :=
    pairwiseMax_equiv h
  rw [linCode_pairwiseMax hsum1, linCode_pairwiseMax hsum2] at hmaxpm
  clear h
  have hmaxle : max a (max b c) ≤ n := by omega
  have hmaxle' : max A (max B C) ≤ n := by omega
  have hmax : max a (max b c) = max A (max B C) := by
    generalize max a (max b c) = x at hminpm hmaxle
    generalize max A (max B C) = y at hminpm hmaxle'
    omega
  have hminle : min a (min b c) ≤ n := by omega
  have hminle' : min A (min B C) ≤ n := by omega
  have hmin : min a (min b c) = min A (min B C) := by
    generalize min a (min b c) = x at hmaxpm hminle
    generalize min A (min B C) = y at hmaxpm hminle'
    omega
  have hmid : (a + b + c - max a (max b c) - min a (min b c)) =
      (A + B + C - max A (max B C) - min A (min B C)) := by
    rw [hsum1, hsum2, hmax, hmin]
  exact ⟨hmax, hmin, hmid⟩
end N4Code
