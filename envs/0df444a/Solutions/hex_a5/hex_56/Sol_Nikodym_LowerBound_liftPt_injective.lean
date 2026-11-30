-- Prove2me | solution 1 for Nikodym.LowerBound.liftPt_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:43:58.896043+00:00
-- url     : https://prove2.me/submissions/636505aa-9768-449c-afaa-321e574ec883

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
namespace Nikodym.LowerBound
theorem _root_.solution : Function.Injective (liftPt (K := K) (d := d) (F := F)) := by
  intro x y hxy
  ext i
  exact (algebraMap F K).injective (congrFun hxy i)
end Nikodym.LowerBound
