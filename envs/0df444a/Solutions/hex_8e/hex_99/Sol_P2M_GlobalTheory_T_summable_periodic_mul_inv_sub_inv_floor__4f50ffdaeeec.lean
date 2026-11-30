-- Prove2me | solution 1 for P2M_GlobalTheory_T_summable_periodic_mul_inv_sub_inv_floor__4f50ffdaeeec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:22:30.919637+00:00
-- url     : https://prove2.me/submissions/3616282a-4e93-471c-b5d3-ce0338c4e0db

import Mathlib
import Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummablePeriodicMulInvSubInvFloor
import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_dd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummablePeriodicMulInvSubInvFloorStatement
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_summable_periodic_mul_inv_sub_inv_floor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : ℕ) (φ : ZMod L → ℂ) (z : ℂ), 0 < L → 0 < z.im → Summable (fun d : ℤ => φ d * ((z + d)⁻¹ - (z + (L * (d / L) : ℤ))⁻¹)) := by
  first | exact @GlobalTheory.summable_periodic_mul_inv_sub_inv_floor | exact GlobalTheory.summable_periodic_mul_inv_sub_inv_floor | (intros; apply GlobalTheory.summable_periodic_mul_inv_sub_inv_floor <;> assumption)
end _root_.GlobalTheory.T
