-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.normal_form_of_S
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:20:48.354261+00:00
-- url     : https://prove2.me/submissions/185ae6e5-6a23-44ef-a033-0a0496d66509

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1c.hex_cb.Thm_Formalism_FourierDecayAlt_P_NFx3_normalFormOfS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : Formalism.FourierDecayAlt.NF.NormalFormOfS := by
  first
  | exact Formalism.FourierDecayAlt.P.NFx3.normalFormOfS
  | (intros; exact Formalism.FourierDecayAlt.P.NFx3.normalFormOfS)
  | (apply Formalism.FourierDecayAlt.P.NFx3.normalFormOfS <;> first | assumption | infer_instance)
