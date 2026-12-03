-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_CoboundaryOfGenerator_aux7__d0a100af0a00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T19:59:08.487606+00:00
-- url     : https://prove2.me/submissions/fa26bb89-52fa-4719-b64d-99fb5fce6bb6

import Mathlib
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux7
theorem _root_.solution.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R],
      @RingHomSurjective R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))) := by
  intro R _
  exact ⟨Function.surjective_id⟩
end UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux7
