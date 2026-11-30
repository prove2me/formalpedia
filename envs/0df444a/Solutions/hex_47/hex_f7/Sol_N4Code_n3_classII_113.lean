-- Prove2me | solution 1 for N4Code.n3_classII_113
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:46.492996+00:00
-- url     : https://prove2.me/submissions/62583c56-fb8d-4347-96a0-f8b9ea6ece05

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (h1 : count C 1 = 2) (h3 : count C 3 = 1)
    (h5 : count C 5 = 0) (h6 : count C 6 = 0) : ClassII C := by
  have htot : totalCounts C ({1, 3, 5, 6} : Finset ℕ) = 3 := by
    unfold totalCounts
    simp [Finset.sum_insert]
    omega
  exact ⟨by rw [h1]; norm_num, htot,
    Or.inr ⟨⟨1, by rw [h1]⟩, ⟨0, by rw [h3]; rfl⟩, ⟨0, by rw [h5]⟩, ⟨0, by rw [h6]⟩⟩⟩
end N4Code
