-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_lineRes_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:29.116068+00:00
-- url     : https://prove2.me/submissions/cd2cd2e0-e5d4-4dbd-9076-357545fd2a38

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_a2.hex_a5.Thm_Nikodym_LowerBound_natDegree_lineRes_monomial_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (f : MvPolynomial (Fin d) K) :
    (lineRes b v f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
  exact (natDegree_lineRes_monomial_le b v α _).trans (le_totalDegree hα)
end Nikodym.LowerBound
