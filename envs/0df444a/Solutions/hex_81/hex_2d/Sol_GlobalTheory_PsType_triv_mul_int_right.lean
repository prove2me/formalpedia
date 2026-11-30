-- Prove2me | solution 1 for GlobalTheory.PsType.triv_mul_int_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:31:42.080379+00:00
-- url     : https://prove2.me/submissions/6aa9c07f-0ccf-4b4c-970f-382edf40c2d5

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_28.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupMulClosed
import Theorems.hex_1c.hex_5b.Thm_GlobalTheory_PsType_triv_mul_int_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PsType
theorem _root_.solution (χ : kˣ →* ℂˣ) {x y : k} (hy : valuation k y ≤ 1) (hx : Triv χ x) :
    Triv χ (x * y) := by
  rw [mul_comm]; exact triv_mul_int_left χ hy hx
end GlobalTheory.PsType
