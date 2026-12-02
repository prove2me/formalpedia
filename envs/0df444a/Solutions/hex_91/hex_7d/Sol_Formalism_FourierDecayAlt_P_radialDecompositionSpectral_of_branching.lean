-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.radialDecompositionSpectral_of_branching
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T15:33:19.109837+00:00
-- url     : https://prove2.me/submissions/481d3c29-d34b-42c4-9297-e8f20759b7cd

import Definitions.hex_e9.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DeterminantGeneric
import Definitions.hex_39.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliTwoByTwo
import Definitions.hex_b8.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QRadialDecompositionOfPieces
import Definitions.hex_bb.hex_da.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnTPres
import Definitions.hex_4c.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialDecompositionSpectralOfBranching
import Theorems.hex_c2.hex_40.Thm_Formalism_FourierDecayAlt_P_operator_preserves_fusion_forms
import Theorems.hex_62.hex_15.Thm_Formalism_FourierDecayAlt_P_right_type_action
import Theorems.hex_09.hex_9a.Thm_Formalism_FourierDecayAlt_P_capelli_two_by_two
import Theorems.hex_f8.hex_a0.Thm_Formalism_FourierDecayAlt_P_contractions_covariant
import Theorems.hex_a3.hex_d5.Thm_Formalism_FourierDecayAlt_Q_Adapted_chat2Adapted_of
import Theorems.hex_2e.hex_5f.Thm_Formalism_FourierDecayAlt_P_q_radial_decomposition_of_pieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
theorem solution : Branching → RadialDecompositionSpectral := by
  first
  | exact (fun hB => Formalism.FourierDecayAlt.P.q_radial_decomposition_of_pieces (Formalism.FourierDecayAlt.Q.Adapted.chat2Adapted_of Formalism.FourierDecayAlt.P.contractions_covariant) Formalism.FourierDecayAlt.P.contractions_covariant Formalism.FourierDecayAlt.P.capelli_two_by_two Formalism.FourierDecayAlt.P.right_type_action hB Formalism.FourierDecayAlt.P.operator_preserves_fusion_forms)
  | (intros; exact (fun hB => Formalism.FourierDecayAlt.P.q_radial_decomposition_of_pieces (Formalism.FourierDecayAlt.Q.Adapted.chat2Adapted_of Formalism.FourierDecayAlt.P.contractions_covariant) Formalism.FourierDecayAlt.P.contractions_covariant Formalism.FourierDecayAlt.P.capelli_two_by_two Formalism.FourierDecayAlt.P.right_type_action hB Formalism.FourierDecayAlt.P.operator_preserves_fusion_forms))
  | (apply Formalism.FourierDecayAlt.P.q_radial_decomposition_of_pieces <;> first | assumption | infer_instance)
