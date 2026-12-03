-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux2__94eea49fa1b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T21:29:03.331065+00:00
-- url     : https://prove2.me/submissions/2b628d2a-b504-4a33-ae1c-56ab8dc010d1

import Mathlib
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ConjugationByInvolution.aux2
theorem _root_.solution.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.ConjugationByInvolution.Jmat R m * UpperTheory.Reformulated.B.ConjugationByInvolution.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by
  intro R _ m
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [UpperTheory.Reformulated.B.ConjugationByInvolution.Jmat, Matrix.one_apply, eq_comm]
  · intro b _ hb
    simp [UpperTheory.Reformulated.B.ConjugationByInvolution.Jmat, hb]
  · intro hb
    exact absurd (Finset.mem_univ _) hb
end UpperTheory.Reformulated.B.ConjugationByInvolution.aux2
