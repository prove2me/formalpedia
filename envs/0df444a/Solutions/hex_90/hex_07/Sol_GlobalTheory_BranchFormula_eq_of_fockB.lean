-- Prove2me | solution 1 for GlobalTheory.BranchFormula.eq_of_fockB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:51.726411+00:00
-- url     : https://prove2.me/submissions/9d9a4ce5-efc6-4a08-87eb-35cf027acf79

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply
import Theorems.hex_53.hex_79.Thm_Formalism_L2_DIV_pairB_apply
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable (K : Type) [Field K] (ι : Type) {N n : ℕ} (hN : N = n + 1)
variable {K ι} [Fintype ι] [CharZero K]
namespace GlobalTheory.BranchFormula
theorem _root_.solution (sg : ι → DomWeight n) {x x' : VV K sg}
    (h : ∀ y ∈ VV K sg, fockB (x : Pol K ι n) y = fockB (x' : Pol K ι n) y) : x = x' := by
  rw [← sub_eq_zero]
  refine (pairingBNondegenerate_holds K ι n sg).1 _ fun y => ?_
  rw [map_sub, LinearMap.sub_apply, pairBK_apply, pairBK_apply, pairB_apply, pairB_apply, h y y.2, sub_self]
end GlobalTheory.BranchFormula
