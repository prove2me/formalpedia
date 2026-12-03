-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.tateZeroEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:05:28.196697+00:00
-- url     : https://prove2.me/submissions/147398bd-8140-4981-a2c1-273b30d5f2e8

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_a8.hex_a9.Def_GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution {F E : FiniteSubfield} (h : F ≤ E) (c : IdeleClassGroup F.1) :
    tateZeroEquiv h (fixedEquiv F c : tateZero IdeleClassLimit F.1.fixingSubgroup
      E.1.fixingSubgroup) = (c : IdeleClassGroup F.1 ⧸ (FiniteSubfield.ideleClassNorm h).range) := by
  rw [tateZeroEquiv, QuotientGroup.congr_mk]
  exact congrArg _ ((fixedEquiv F).symm_apply_apply c)
end GroundTheory.Global.IdeleClassLimit
