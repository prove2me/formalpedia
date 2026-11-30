-- Prove2me | solution 1 for N4Code.linCode_pairwiseMin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:22.903546+00:00
-- url     : https://prove2.me/submissions/4473fc3e-ec0e-4c0b-a796-0eec2305b94b

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_fa.hex_e0.Thm_N4Code_linCode_hDist_03
import Theorems.hex_cf.hex_7c.Thm_N4Code_linCode_hDist_13
import Theorems.hex_09.hex_8d.Thm_N4Code_linCode_hDist_23
import Theorems.hex_33.hex_70.Thm_N4Code_pairwiseMin_le_all
import Theorems.hex_08.hex_ef.Thm_N4Code_pairwiseMin_mem
import Theorems.hex_f4.hex_f7.Thm_N4Code_linCode_rowDist_mem

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (hsum : a + b + c = n) :
    pairwiseMin (linCode a b c hsum) = n - max a (max b c) := by
  apply le_antisymm
  · have h1 : pairwiseMin (linCode a b c hsum) ≤ a + b := by
      rw [← linCode_hDist_03 hsum]
      exact pairwiseMin_le_all (C := linCode a b c hsum) (i := ⟨0, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
    have h2 : pairwiseMin (linCode a b c hsum) ≤ a + c := by
      rw [← linCode_hDist_13 hsum]
      exact pairwiseMin_le_all (C := linCode a b c hsum) (i := ⟨1, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
    have h3 : pairwiseMin (linCode a b c hsum) ≤ b + c := by
      rw [← linCode_hDist_23 hsum]
      exact pairwiseMin_le_all (C := linCode a b c hsum) (i := ⟨2, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
    omega
  · rcases pairwiseMin_mem (linCode a b c hsum) with ⟨i, j, hij, hmem⟩
    rw [hmem]
    rcases linCode_rowDist_mem hsum hij with hmem' | hmem' | hmem'
    · rw [hmem']; omega
    · rw [hmem']; omega
    · rw [hmem']; omega
end N4Code
