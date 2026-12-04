-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.hat_lagrange_decay_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:20:22.866707+00:00
-- url     : https://prove2.me/submissions/4f38ba14-2032-4030-9f28-5437ef88b578

import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_54.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatLagrange
import Theorems.hex_9d.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutMP_jdl_interp
import Theorems.hex_83.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx3_G_raising_operator_polynomial
import Theorems.hex_80.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx3_L_raising_variant_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : JDHatLagrange := by
  intro P L ν hν y
  exact ⟨jdl_interp (fun s => L.R0 s) (P.r + 1) (Formalism.FourierDecayAlt.P.MAx3.G.raising_operator_polynomial P L 0) ν hν y,
    jdl_interp (fun s => L.R0v s) (P.r + 1) (Formalism.FourierDecayAlt.P.MAx3.L.raising_variant_polynomial P L 0) ν hν y⟩
end Formalism.FourierDecayAlt.P.CutMP
