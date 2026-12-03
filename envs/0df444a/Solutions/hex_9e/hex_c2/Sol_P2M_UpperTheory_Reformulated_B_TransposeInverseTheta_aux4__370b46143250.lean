-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_TransposeInverseTheta_aux4__370b46143250
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T21:31:26.756245+00:00
-- url     : https://prove2.me/submissions/777db809-ca35-445e-b79f-5013974942fe

import Mathlib
import Definitions.hex_6f.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransposeInverseTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.TransposeInverseTheta.aux4
theorem _root_.solution.{u_1} :
    ∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {R : Type u_1} [inst_2 : CommRing R] (g : GL n R),
      (↑g⁻¹ : Matrix n n R).transpose * (↑g : Matrix n n R).transpose = (1 : Matrix n n R) := by
  intro n _ _ R _ g
  rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
end UpperTheory.Reformulated.B.TransposeInverseTheta.aux4
