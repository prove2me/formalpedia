-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_SignActionTheta_aux2__de22bf54ba86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T21:17:16.668501+00:00
-- url     : https://prove2.me/submissions/be0b2930-61f7-4760-abc3-2bd0870c1525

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

namespace UpperTheory.Reformulated.B.SignActionTheta.aux2
theorem _root_.solution.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.SignActionTheta.Jmat R m * UpperTheory.Reformulated.B.SignActionTheta.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by
  intro R _ m
  ext i j
  simp only [UpperTheory.Reformulated.B.SignActionTheta.Jmat, Matrix.mul_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.rev_rev, Matrix.one_apply]
  simp only [eq_comm]
end UpperTheory.Reformulated.B.SignActionTheta.aux2
