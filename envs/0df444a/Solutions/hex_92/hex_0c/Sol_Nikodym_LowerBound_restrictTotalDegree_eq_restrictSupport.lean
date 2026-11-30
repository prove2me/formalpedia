-- Prove2me | solution 1 for Nikodym.LowerBound.restrictTotalDegree_eq_restrictSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:09.602718+00:00
-- url     : https://prove2.me/submissions/71274720-61c2-45f4-9133-781f67845485

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_26.hex_5a.Thm_Nikodym_LowerBound_mem_exponentsLE

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) :
    restrictTotalDegree (Fin d) K t =
      restrictSupport K (↑(exponentsLE d t) : Set (Fin d →₀ ℕ)) := by
  rw [restrictTotalDegree]
  congr 1
  ext α
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_exponentsLE]
  rfl
end Nikodym.LowerBound
