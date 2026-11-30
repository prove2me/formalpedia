-- Prove2me | solution 1 for GlobalTheory.LowestTypes.below_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:40:30.98913+00:00
-- url     : https://prove2.me/submissions/42d14401-8dc8-449a-82fa-58ec3255a310

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_LowestTypes_below_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes
namespace GlobalTheory.LowestTypes
theorem _root_.solution (l : List ℚ) (v : ℚ) : below l v ≤ l.length := by
  obtain ⟨k, hk, h⟩ := below_nat l v
  rw [hk]; exact_mod_cast h
end GlobalTheory.LowestTypes
