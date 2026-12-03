-- Prove2me | solution 1 for UpperTheory.Reformulated.B.AntidiagonalTranspose.conj_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T21:31:26.873797+00:00
-- url     : https://prove2.me/submissions/e11571de-0383-4c60-9119-584fd2ffb732

import Mathlib
import Definitions.hex_cb.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.AntidiagonalTranspose
theorem _root_.solution :
    ∀ {G R : Type} [inst : Group G] [inst_1 : CommRing R] {m : ℕ} (h : GL (Fin m) R) (r : G →* UpperTheory.Reformulated.B.AntidiagonalTranspose.GG m R)
      (g : G),
      ((UpperTheory.Reformulated.B.AntidiagonalTranspose.conjBy h r : G → UpperTheory.Reformulated.B.AntidiagonalTranspose.GG m R) g).right = ((r : G → UpperTheory.Reformulated.B.AntidiagonalTranspose.GG m R) g).right := by
  intro G R _ _ m h r g
  simp [UpperTheory.Reformulated.B.AntidiagonalTranspose.conjBy, MulAut.conj_apply]
end UpperTheory.Reformulated.B.AntidiagonalTranspose
