-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.derivative_cost_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:44:00.403229+00:00
-- url     : https://prove2.me/submissions/d68a4c25-c365-45d6-971d-c40d7bc8174c

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_26.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UsCost
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_87.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryU1Truncated
import Theorems.hex_75.hex_13.Thm_Formalism_FourierDecayAlt_P_Ux6_coordinate_sizes_of_hypotheses
import Theorems.hex_64.hex_99.Thm_Formalism_FourierDecayAlt_P_aux_statement_17
import Theorems.hex_ff.hex_3b.Thm_Formalism_FourierDecayAlt_P_block3_apply_embedding
import Theorems.hex_90.hex_00.Thm_Formalism_FourierDecayAlt_P_directions_in_parabolic
import Theorems.hex_91.hex_a7.Thm_Formalism_FourierDecayAlt_P_hat_z_on_slice
import Theorems.hex_3b.hex_cf.Thm_Formalism_FourierDecayAlt_P_radical_parametrisation
import Theorems.hex_6d.hex_8d.Thm_Formalism_FourierDecayAlt_P_slice_left_coordinates
import Theorems.hex_a7.hex_b7.Thm_Formalism_FourierDecayAlt_P_slice_membership
import Theorems.hex_b6.hex_b6.Thm_Formalism_FourierDecayAlt_P_slice_right_coordinates
import Theorems.hex_91.hex_68.Thm_Formalism_FourierDecayAlt_P_slice_z_coordinates
import Theorems.hex_f8.hex_2b.Thm_operator_word_cost


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.U.DerivativeCost := by
  have hS : Formalism.FourierDecayAlt.U.SliceMem := Formalism.FourierDecayAlt.P.slice_membership
  have h21 : Formalism.FourierDecayAlt.U.SliceCoordinateSizes :=
    Formalism.FourierDecayAlt.P.Ux6.coordinate_sizes_of_hypotheses hS Formalism.FourierDecayAlt.P.block3_apply_embedding Formalism.FourierDecayAlt.P.aux_statement_17
      Formalism.FourierDecayAlt.P.hat_z_on_slice
  exact operator_word_cost hS Formalism.FourierDecayAlt.P.radical_parametrisation Formalism.FourierDecayAlt.P.slice_right_coordinates
    Formalism.FourierDecayAlt.P.slice_left_coordinates Formalism.FourierDecayAlt.P.slice_z_coordinates Formalism.FourierDecayAlt.P.directions_in_parabolic h21
end Formalism.FourierDecayAlt.P
