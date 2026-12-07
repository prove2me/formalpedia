-- Prove2me | solution 2 for Formalism.BasicNotions.Ranks.f_eq_ord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:53.501952+00:00
-- url     : https://prove2.me/submissions/5ac9f1aa-b5eb-4e7b-9c80-c1d8f8999823

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.HC
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.Ranks
variable (R : Ranks)
theorem solution : R.f = 2 * R.ord := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
