-- Prove2me | solution 1 for GlobalTheory.FN.den_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:56:17.43305+00:00
-- url     : https://prove2.me/submissions/50e355db-c22e-411f-9e63-fb16427ac7cd

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_86.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExpUpper
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.QFam GlobalTheory.KZ
open ReciprocityTheory.ChartRestriction.L1 (DD jT)
open GlobalTheory GlobalTheory.FN
attribute [instance] Frac.fld Frac.alg
namespace GlobalTheory.FN
theorem _root_.solution {Ω : Type} [Field Ω] : Den (0 : HahnSeries ℚ Ω) := ⟨1, one_pos, fun r h => (h (by simp)).elim⟩
end GlobalTheory.FN
