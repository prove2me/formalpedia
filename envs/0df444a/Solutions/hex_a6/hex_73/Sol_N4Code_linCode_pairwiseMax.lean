-- Prove2me | solution 1 for N4Code.linCode_pairwiseMax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:25.944355+00:00
-- url     : https://prove2.me/submissions/48bff8cf-d7de-4fba-a749-5395481bc2b2

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_fa.hex_e0.Thm_N4Code_linCode_hDist_03
import Theorems.hex_cf.hex_7c.Thm_N4Code_linCode_hDist_13
import Theorems.hex_09.hex_8d.Thm_N4Code_linCode_hDist_23
import Theorems.hex_da.hex_ee.Thm_N4Code_pairwiseMax_ge_all
import Theorems.hex_ca.hex_14.Thm_N4Code_pairwiseMax_mem
import Theorems.hex_f4.hex_f7.Thm_N4Code_linCode_rowDist_mem

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (hsum : a + b + c = n) :
    pairwiseMax (linCode a b c hsum) = n - min a (min b c) := by
  apply le_antisymm
  · rcases pairwiseMax_mem (linCode a b c hsum) with ⟨i, j, hij, hmem⟩
    rw [hmem]
    rcases linCode_rowDist_mem hsum hij with hmem' | hmem' | hmem'
    · rw [hmem']; omega
    · rw [hmem']; omega
    · rw [hmem']; omega
  · have h1 : a + b ≤ pairwiseMax (linCode a b c hsum) := by
      rw [← linCode_hDist_03 hsum]
      exact pairwiseMax_ge_all (C := linCode a b c hsum) (i := ⟨0, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
    have h2 : a + c ≤ pairwiseMax (linCode a b c hsum) := by
      rw [← linCode_hDist_13 hsum]
      exact pairwiseMax_ge_all (C := linCode a b c hsum) (i := ⟨1, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
    have h3 : b + c ≤ pairwiseMax (linCode a b c hsum) := by
      rw [← linCode_hDist_23 hsum]
      exact pairwiseMax_ge_all (C := linCode a b c hsum) (i := ⟨2, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
    omega
end N4Code
