-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.normal_form_from_module
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:22:54.676547+00:00
-- url     : https://prove2.me/submissions/fa473c55-7c78-4cac-a091-ae5c7104d3a3

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_29.hex_f1.Thm_Formalism_FourierDecayAlt_P_NFx3_normalFormFromModuleOfParts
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
theorem solution : Formalism.FourierDecayAlt.NF.NormalFormFromModuleOfParts := by
  first
  | exact Formalism.FourierDecayAlt.P.NFx3.normalFormFromModuleOfParts
  | (intros; exact Formalism.FourierDecayAlt.P.NFx3.normalFormFromModuleOfParts)
  | (apply Formalism.FourierDecayAlt.P.NFx3.normalFormFromModuleOfParts <;> first | assumption | infer_instance)
