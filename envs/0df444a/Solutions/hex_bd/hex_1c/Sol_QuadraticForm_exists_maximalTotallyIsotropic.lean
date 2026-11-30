-- Prove2me | solution 1 for QuadraticForm.exists_maximalTotallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:58:28.629358+00:00
-- url     : https://prove2.me/submissions/15baefb1-f35e-493b-a1b5-b1b199a042fb

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
import Theorems.hex_04.hex_4c.Thm_QuadraticForm_isMaximalTotallyIsotropic_of_finrank_eq_wittIndex

set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace QuadraticForm
theorem _root_.solution (Q : QuadraticForm K V) :
    ∃ W : Submodule K V, Q.IsMaximalTotallyIsotropic W := by
  rcases Q.exists_isTotallyIsotropic_finrank_eq_wittIndex with ⟨W, hW, hWdim⟩
  exact ⟨W, Q.isMaximalTotallyIsotropic_of_finrank_eq_wittIndex hW hWdim⟩
end QuadraticForm
