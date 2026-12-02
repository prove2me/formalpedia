-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.border_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:31:39.261648+00:00
-- url     : https://prove2.me/submissions/f1a22bc0-f3ee-4a4d-98f7-de8624c97e1f

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_aa.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BorderedDeterminants
import Theorems.hex_40.hex_2f.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_borderLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
theorem solution : Qr.BorderLast := by
  first
  | exact Formalism.FourierDecayAlt.P.BorderedDeterminants.borderLast
  | (intros; exact Formalism.FourierDecayAlt.P.BorderedDeterminants.borderLast)
  | (apply Formalism.FourierDecayAlt.P.BorderedDeterminants.borderLast <;> first | assumption | infer_instance)
