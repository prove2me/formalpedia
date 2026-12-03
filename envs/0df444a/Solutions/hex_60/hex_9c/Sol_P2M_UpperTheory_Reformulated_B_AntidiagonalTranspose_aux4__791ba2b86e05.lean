-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux4__791ba2b86e05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:31:22.263162+00:00
-- url     : https://prove2.me/submissions/7545f10c-0a99-42c5-813b-2d33267c0c18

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

namespace UpperTheory.Reformulated.B.AntidiagonalTranspose.aux4
theorem _root_.solution.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g⁻¹ : Matrix n n R).transpose * (↑g : Matrix n n R).transpose = (1 : Matrix n n R) := by
  intro n _ _ R _ g
  rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
end UpperTheory.Reformulated.B.AntidiagonalTranspose.aux4
