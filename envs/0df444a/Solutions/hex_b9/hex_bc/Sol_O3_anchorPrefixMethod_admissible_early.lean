-- Prove2me | solution 1 for O3.anchorPrefixMethod_admissible_early
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:59.176082+00:00
-- url     : https://prove2.me/submissions/2e00e36a-d96a-4830-8472-a8ec816c1def

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
import Theorems.hex_3d.hex_cc.Thm_O3_anchorPrefixMethod_early_exact
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {p : ℝ}
    (P : AdmissibleInstance d p)
    (hsmall : lpNorm (conjugateExponent p) (P.grad P.x0) ≤ P.eps) :
    ∃ result,
      (anchorPrefixMethod d).run P.oracle P.methodInput 2 = some result ∧
      result.returned = P.x0 ∧
      result.queries = [P.oracle.observe P.x0] ∧
      result.callCount = 1 ∧
      TraceExact P.oracle result.queries ∧
      result.returnedWasQueried := by
  simpa [AdmissibleInstance.methodInput, AdmissibleInstance.oracle] using
    (anchorPrefixMethod_early_exact P.oracle P.methodInput hsmall)
end O3
