-- Prove2me | solution 1 for GlobalTheory.T.holAtlas_integral_fin_sum_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:40:56.653319+00:00
-- url     : https://prove2.me/submissions/46074856-f769-44b9-8a5e-201857f20c3d

import Mathlib
import Definitions.hex_d2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompact
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Theorems.hex_40.hex_9d.Thm_GlobalTheory_CxForm_IntegralSum_integral_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) {N : ℕ} (α : Fin N → A.Fld), (∀ j, A.IsForm (α j)) → A.integral (∑ j, α j) = ∑ j, A.integral (α j) := by
  first | exact @GlobalTheory.CxForm.IntegralSum.integral_sum | exact GlobalTheory.CxForm.IntegralSum.integral_sum | (intros; apply GlobalTheory.CxForm.IntegralSum.integral_sum <;> assumption)
end _root_.GlobalTheory.T
