-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.euler_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:54:04.936785+00:00
-- url     : https://prove2.me/submissions/1ac4da87-27cc-4156-b39a-1185960008c7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_d3.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_comp_ev
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_congr
import Theorems.hex_77.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_mul
import Theorems.hex_29.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_diff
import Theorems.hex_f6.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_coord
import Theorems.hex_6e.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_diff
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (v w : M.Var r) (f : SmQ r TT) (q : Qp r TT) :
    ((eulerQ v (eulerQ w f) : SmQ r TT) : Qp r TT → ℂ) q =
      coordE v q.1 * ((if v = w then 1 else 0) * wirt w (ext (f : Qp r TT → ℂ)) q.1 +
        coordE w q.1 * wirt v (wirt w (ext (f : Qp r TT → ℂ))) q.1) := by
  rw [eulerQ_apply]
  have h1 : ext ((eulerQ w f : SmQ r TT) : Qp r TT → ℂ) =ᶠ[nhds q.1]
      fun y => coordE w y * wirt w (ext (f : Qp r TT → ℂ)) y :=
    ext_comp_ev (fun y => coordE w y * wirt w (ext (f : Qp r TT → ℂ)) y) q.2
  rw [wirt_congr v h1, wirt_mul v (coordE_diff w q.1) (wirt_diff f.2 w q.2), wirt_coord]
end Formalism.FourierDecayAlt.P.MAx1.An
