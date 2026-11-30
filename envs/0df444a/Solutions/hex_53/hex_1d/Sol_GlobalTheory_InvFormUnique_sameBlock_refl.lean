-- Prove2me | solution 1 for GlobalTheory.InvFormUnique.sameBlock_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:51:44.123378+00:00
-- url     : https://prove2.me/submissions/f6688bce-086b-4ced-8b6d-d771767edae5

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_ed.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerEqOfIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.InvFormUnique
namespace GlobalTheory.InvFormUnique
theorem _root_.solution {p q : ℕ} (a : Ix p q) : sameBlock a a := by
  cases a <;> exact True.intro
end GlobalTheory.InvFormUnique
