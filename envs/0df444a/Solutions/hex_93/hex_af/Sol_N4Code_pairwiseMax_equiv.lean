-- Prove2me | solution 1 for N4Code.pairwiseMax_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:36.723952+00:00
-- url     : https://prove2.me/submissions/cf081304-4c6e-4c0b-8a7f-b88347088464

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_ac.hex_a3.Thm_N4Code_hammingDist_row_equiv
import Theorems.hex_da.hex_ee.Thm_N4Code_pairwiseMax_ge_all
import Theorems.hex_ca.hex_14.Thm_N4Code_pairwiseMax_mem

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (h : Equivalent C C') :
    pairwiseMax C = pairwiseMax C' := by
  apply le_antisymm
  · rcases pairwiseMax_mem C with ⟨i, j, hij, hmem⟩
    rw [hmem]
    rcases hammingDist_row_equiv h with ⟨ρ, hd⟩
    have hd' : hammingDist (row C i) (row C j) = hammingDist (row C' (ρ.symm i)) (row C' (ρ.symm j)) := by
      rw [hd (ρ.symm i) (ρ.symm j)]
      simp [ρ.apply_symm_apply]
    rw [hd']
    exact pairwiseMax_ge_all (C := C') (i := ρ.symm i) (j := ρ.symm j) (by
      intro h
      exact hij (ρ.symm.injective h))
  · rcases pairwiseMax_mem C' with ⟨i, j, hij, hmem⟩
    rw [hmem]
    rcases hammingDist_row_equiv h with ⟨ρ, hd⟩
    rw [hd i j]
    exact pairwiseMax_ge_all (C := C) (i := ρ i) (j := ρ j) (by
      intro h
      exact hij (ρ.injective h))
end N4Code
