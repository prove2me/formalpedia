-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.PW.homAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:50.083894+00:00
-- url     : https://prove2.me/submissions/ceeb9e9a-6c13-4392-ba1d-f0d62c6195f7

import Definitions.hex_d5.hex_45.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementA
import Definitions.hex_f5.hex_0b.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_HomRelationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Finset
variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [DecidableEq ι]
theorem solution (EV : ι → ι → Module.End K V) (EW : ι → ι → Module.End K W) (a b : ι) (φ : V →ₗ[K] W) (x : V) :
    homAct EV EW a b φ x = EW a b (φ x) - φ (EV a b x) := by 
  rfl
