-- Prove2me | solution 2 for GroundTheory.Brauer.BrauerGroup.one_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:20:50.394192+00:00
-- url     : https://prove2.me/submissions/14240c69-5dd3-442c-8e09-26245b7c558e

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct
universe u v w
variable (K : Type u) [Field K]
variable {K}
theorem solution : (1 : BrauerGroup.{u, u} K) = ⟦oneCSA K⟧ := by 
  rfl
