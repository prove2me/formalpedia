-- Prove2me | solution 1 for GlobalTheory.T.isCompact_detSqrtCover_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:59.562736+00:00
-- url     : https://prove2.me/submissions/19d8d76a-d192-45d4-afbd-e8bf039f46f0

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactDetSqrtCoverMaxCompact
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_ce.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactDetSqrtCoverMaxCompactStatement
import Theorems.hex_04.hex_1e.Thm_GlobalTheory_PolarU_isCompact_Kset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (T : GrpData p q), IsCompact T.Kset := by
  first | exact @GlobalTheory.PolarU.isCompact_Kset | exact GlobalTheory.PolarU.isCompact_Kset | (intros; apply GlobalTheory.PolarU.isCompact_Kset <;> assumption)
end _root_.GlobalTheory.T
