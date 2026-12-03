-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_SignActionTheta_aux11__d3ecb24e4aad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T21:17:17.500531+00:00
-- url     : https://prove2.me/submissions/cb4f4d60-b8dd-48d4-a232-d618985e2351

import Mathlib
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.SignActionTheta.aux11
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R],
      (if (1 : ℤˣ) = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.SignActionTheta.thetaAut m R) =
        (1 : MulAut (GL (Fin m) R)) := by
  intro m R _
  exact if_pos rfl
end UpperTheory.Reformulated.B.SignActionTheta.aux11
