-- Prove2me | solution 1 for SeidelMatrixCore.quad15Y_mod3_disjoint_from_2m_sub_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:11:11.945056+00:00
-- url     : https://prove2.me/submissions/c555cdac-95ec-4355-8da5-961ab77a455e

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1
import Theorems.hex_3a.hex_4e.Thm_SeidelMatrixCore_quad15Y_mod3_triple

open SeidelMatrixCore

theorem solution (m : Nat) (h3 : (2 * m + 1) % 3 = 0) :
    quad15Y m % 3 ≠ 0 := by
  have hm := (quad15Y_mod3_triple m).1
  omega
