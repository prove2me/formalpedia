-- Prove2me | solution 2 for GlobalTheory.Mem.Num.Chosen.iota_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:35:11.027254+00:00
-- url     : https://prove2.me/submissions/9eb80f11-10d9-448f-a2af-c832fa16c1b6

import Mathlib
import Definitions.hex_6b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EvenCeil
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Num
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits NumberField
open GlobalTheory.Mem.Num.Chosen
theorem solution (φ : Formalism.HC.Frame) (t : φ.A) : φ.iotaInv (φ.tau1 t).2 = t := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
