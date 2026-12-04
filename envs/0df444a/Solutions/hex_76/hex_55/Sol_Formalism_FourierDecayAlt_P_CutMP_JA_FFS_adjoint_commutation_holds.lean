-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjoint_commutation_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:12:35.342523+00:00
-- url     : https://prove2.me/submissions/b40c7f1d-3263-47fa-9fa0-c0db80a14a02

import Definitions.hex_64.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjFund
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_fd.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjInt
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Theorems.hex_80.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjComm_of_parts
import Theorems.hex_ce.hex_62.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_fundamental_domain_group
import Theorems.hex_9f.hex_04.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjoint_continuity_holds
import Theorems.hex_fc.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjInt_of_parts
import Theorems.hex_51.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_hermitian_curvature_adjoint_integral
import Theorems.hex_4a.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_unitary_rho_holds
import Theorems.hex_82.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_form_adjoint_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.FFS
theorem solution : AdjComm := by
  exact Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjComm_of_parts (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.fundamental_domain_group) (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjoint_continuity_holds) (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.adjInt_of_parts (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.hermitian_curvature_adjoint_integral) (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.unitary_rho_holds) (Formalism.FourierDecayAlt.P.CutMP.JA.FFS.form_adjoint_holds))
