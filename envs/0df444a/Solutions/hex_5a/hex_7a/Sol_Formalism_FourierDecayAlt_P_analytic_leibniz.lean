-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.analytic_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:51:13.692053+00:00
-- url     : https://prove2.me/submissions/003e9c6f-a550-4bfb-93fe-e9c5d9a5b676

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_74.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_mul
import Theorems.hex_77.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_mul
import Theorems.hex_e7.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_An_eulerQ_apply
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AnLeibniz := by
  intro r TT v f g
  apply Subtype.ext; funext q
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply, eulerQ_apply]
  rw [ext_mul, show ext (f : Qp r TT → ℂ) * ext (g : Qp r TT → ℂ) =
      fun y => ext (f : Qp r TT → ℂ) y * ext (g : Qp r TT → ℂ) y from rfl,
    wirt_mul v (ext_smooth_diff f.2 q.1 q.2) (ext_smooth_diff g.2 q.1 q.2),
    ext_of_mem _ q.2, ext_of_mem _ q.2]
  ring
end Formalism.FourierDecayAlt.P
