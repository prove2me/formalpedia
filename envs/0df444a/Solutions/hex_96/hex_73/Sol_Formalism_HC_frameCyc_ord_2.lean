-- Prove2me | solution 2 for Formalism.HC.frameCyc_ord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:45.153596+00:00
-- url     : https://prove2.me/submissions/2830317c-d51b-4cf7-94d8-5be718c73dc4

import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable (e : ℕ) (a' : ZMod (2 ^ e))
theorem solution : (frameCyc e a').ord = 2 ^ e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
