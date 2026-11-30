-- Prove2me | solution 1 for GlobalTheory.T.exists_valuationSubring_integral_closure_completeDVR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:49:54.099095+00:00
-- url     : https://prove2.me/submissions/b8a74781-c3c1-446f-9564-2d3e2f1e3034

import Mathlib
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_12.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVRStatement
import Theorems.hex_10.hex_5d.Thm_GlobalTheory_LN_exists_valuationSubring_isIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O] (ϖ : O), GlobalTheory.LN.ArcBase O ϖ → ∀ (F : Type) [Field F] [Algebra (FractionRing O) F] [Algebra O F] [IsScalarTower O (FractionRing O) F] [Algebra.IsAlgebraic (FractionRing O) F], ∃ S : ValuationSubring F, ∀ x, x ∈ S ↔ IsIntegral O x := by
  first | exact @GlobalTheory.LN.exists_valuationSubring_isIntegral | exact GlobalTheory.LN.exists_valuationSubring_isIntegral | (intros; apply GlobalTheory.LN.exists_valuationSubring_isIntegral <;> assumption)
end _root_.GlobalTheory.T
