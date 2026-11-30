-- Prove2me | solution 1 for Nikodym.LowerBound.natDegree_gridPoly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:54.101733+00:00
-- url     : https://prove2.me/submissions/63c9765d-bfaf-4d04-8f1e-9835abb92a96

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution : (gridPoly F K).natDegree = Fintype.card F := by
  rw [gridPoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp
end Nikodym.LowerBound
