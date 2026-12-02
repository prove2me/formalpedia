-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.normalFormFromModule_statement
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T23:43:42.589423+00:00
-- url     : https://prove2.me/submissions/e0ad79c5-5905-41ca-9f3c-afc351e612e7

import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Theorems.hex_db.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx3_tyComplete
import Theorems.hex_ec.hex_c5.Thm_Formalism_FourierDecayAlt_P_level_coordinates_commute
import Theorems.hex_50.hex_a4.Thm_Formalism_FourierDecayAlt_P_NFx3_actualSHypOfParts
import Theorems.hex_ee.hex_60.Thm_Formalism_FourierDecayAlt_P_actual_pre_level
import Theorems.hex_2c.hex_c0.Thm_Formalism_FourierDecayAlt_P_theorem_S_ring
import Theorems.hex_29.hex_f1.Thm_Formalism_FourierDecayAlt_P_NFx3_normalFormFromModuleOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : Formalism.FourierDecayAlt.Q.NormalFormFromModule := by
  first
  | exact (Formalism.FourierDecayAlt.P.NFx3.normalFormFromModuleOfParts Formalism.FourierDecayAlt.P.theorem_S_ring Formalism.FourierDecayAlt.P.actual_pre_level Formalism.FourierDecayAlt.P.NFx3.actualSHypOfParts Formalism.FourierDecayAlt.P.level_coordinates_commute Formalism.FourierDecayAlt.P.Mx3.tyComplete)
  | (intros; exact (Formalism.FourierDecayAlt.P.NFx3.normalFormFromModuleOfParts Formalism.FourierDecayAlt.P.theorem_S_ring Formalism.FourierDecayAlt.P.actual_pre_level Formalism.FourierDecayAlt.P.NFx3.actualSHypOfParts Formalism.FourierDecayAlt.P.level_coordinates_commute Formalism.FourierDecayAlt.P.Mx3.tyComplete))
  | (apply Formalism.FourierDecayAlt.P.NFx3.normalFormFromModuleOfParts <;> first | assumption | infer_instance)
