-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux2__b247e97a228d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:31:15.82127+00:00
-- url     : https://prove2.me/submissions/6e630123-ac75-4b28-a742-7b6f12197dc5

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

namespace UpperTheory.Reformulated.B.AntidiagonalTranspose.aux2
theorem _root_.solution.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R] (m : ℕ),
      UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat R m * UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat R m = (1 : Matrix (Fin m) (Fin m) R) := by
  intro R _ m
  ext i j
  simp only [Matrix.mul_apply, UpperTheory.Reformulated.B.AntidiagonalTranspose.Jmat, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.rev_rev]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]
end UpperTheory.Reformulated.B.AntidiagonalTranspose.aux2
