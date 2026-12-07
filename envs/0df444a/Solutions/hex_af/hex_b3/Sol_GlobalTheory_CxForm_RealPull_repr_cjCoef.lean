-- Prove2me | solution 1 for GlobalTheory.CxForm.RealPull.repr_cjCoef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:20:18.440713+00:00
-- url     : https://prove2.me/submissions/8d359134-a499-4d63-95a6-9a93a252b6cf

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}
namespace GlobalTheory.CxForm.RealPull
theorem _root_.solution (α : Alt n) (S : Finset (Fin (n + n))) :
    (bas n).repr (cjCoef n α) S = conj ((bas n).repr α S) := by
  change (bas n).repr (∑ S, conj ((bas n).repr α S) • bas n S) S = _
  rw [Module.Basis.repr_sum_self]
end GlobalTheory.CxForm.RealPull
