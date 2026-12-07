-- Prove2me | solution 2 for Formalism.HC.CharData.toHostRaw_q
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:04.016174+00:00
-- url     : https://prove2.me/submissions/e1948664-ca94-404a-946b-05c80f4349e7

import Definitions.hex_55.hex_05.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSym
import Definitions.hex_5a.hex_87.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
open Formalism.HC.CharData
variable {φ : Frame} (D : CharData φ)
theorem solution : D.toHostRaw.q = D.q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
