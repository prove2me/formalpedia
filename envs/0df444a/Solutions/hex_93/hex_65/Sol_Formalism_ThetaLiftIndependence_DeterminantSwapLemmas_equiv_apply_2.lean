-- Prove2me | solution 2 for Formalism.ThetaLiftIndependence.DeterminantSwapLemmas.equiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:40:49.163917+00:00
-- url     : https://prove2.me/submissions/f8775179-7106-4e5b-91c4-c411cc218995

import Definitions.hex_fa.hex_ab.Def_Formalism_ThetaLiftIndependence_Statement
import Definitions.hex_d6.hex_8b.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_DetSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ThetaLiftIndependence
open Formalism.ThetaLiftIndependence.DeterminantSwapLemmas
variable {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
theorem solution (T : E →ₗ[𝕜] F) (x : (LinearMap.ker T)ᗮ) :
    ((equiv T x : (LinearMap.ker (LinearMap.adjoint T))ᗮ) : F) = T x := by 
  rfl
