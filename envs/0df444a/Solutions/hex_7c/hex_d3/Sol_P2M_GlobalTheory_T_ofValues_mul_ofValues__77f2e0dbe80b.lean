-- Prove2me | solution 1 for P2M_GlobalTheory_T_ofValues_mul_ofValues__77f2e0dbe80b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:27:27.358468+00:00
-- url     : https://prove2.me/submissions/94b65fdb-5654-4174-9d99-28fca3ad9d62

import Mathlib
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValues
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValuesStatement
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_SecForm_ofValues_mul_ofValues


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (α β : V n → V n → ℂ), ofValues α * ofValues β = ofValuesTwo (wedge α β) := by
  first | exact @GlobalTheory.SecForm.ofValues_mul_ofValues | exact GlobalTheory.SecForm.ofValues_mul_ofValues | (intros; apply GlobalTheory.SecForm.ofValues_mul_ofValues <;> assumption)
end _root_.GlobalTheory.T
