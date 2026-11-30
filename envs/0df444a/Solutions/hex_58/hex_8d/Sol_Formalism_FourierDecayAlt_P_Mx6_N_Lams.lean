-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.N_Lams
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:53:16.680798+00:00
-- url     : https://prove2.me/submissions/e7bfb020-c0cd-4f07-a3a6-dde1764183a3

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_af.hex_23.Thm_Formalism_FourierDecayAlt_P_Mx6_star_Lam
import Theorems.hex_aa.hex_03.Thm_Formalism_FourierDecayAlt_P_Mx6_cc_sc
import Theorems.hex_cb.hex_7d.Thm_Formalism_FourierDecayAlt_P_Mx6_Lams_sc
import Theorems.hex_3f.hex_46.Thm_Formalism_FourierDecayAlt_P_Mx6_star_Ns
import Theorems.hex_d1.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx6_star_cz
import Theorems.hex_05.hex_78.Thm_Formalism_FourierDecayAlt_P_Mx6_Ns_Lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx6
open Matrix Finset Polynomial Formalism.FourierDecayAlt.M
noncomputable section
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx6
theorem _root_.solution (hS : NabSS) (u : ℂ) : nabA P * Lams P u = Lams P u * nabA P + cc P * Lams P u := by
  have h := congrArg star (Ns_Lam P hS (star u))
  rw [star_mul, star_sub, star_mul, star_mul, star_Lam, star_Ns, star_cz] at h
  rw [h, cc_sc, Lams_sc]; abel
end Formalism.FourierDecayAlt.P.Mx6
