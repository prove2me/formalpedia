-- Prove2me | solution 2 for Formalism.MainNotions.AuxBlock8.Pf.rpow_nat_lit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:45.041685+00:00
-- url     : https://prove2.me/submissions/52c2df8a-b3e7-4a52-9752-3a4184a822da

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
theorem solution (x : ℝ) (n : ℕ) : x ^ ((n : ℕ) : ℝ) = x ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
