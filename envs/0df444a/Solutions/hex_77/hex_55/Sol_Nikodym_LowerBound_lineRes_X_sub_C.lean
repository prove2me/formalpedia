-- Prove2me | solution 1 for Nikodym.LowerBound.lineRes_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:47:17.071458+00:00
-- url     : https://prove2.me/submissions/326ebbf8-2486-42db-a77b-fe51a660a447

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → K) (a : K) (i : Fin d) :
    lineRes b v (X i - C (b i + a * v i)) =
      Polynomial.C (v i) * (Polynomial.X - Polynomial.C a) := by
  simp only [map_sub, lineRes_X, lineRes_C, map_add, map_mul]
  ring
end Nikodym.LowerBound
