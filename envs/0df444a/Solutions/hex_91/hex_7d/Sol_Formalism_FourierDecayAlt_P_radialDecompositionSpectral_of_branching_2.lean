-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.radialDecompositionSpectral_of_branching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:18.304816+00:00
-- url     : https://prove2.me/submissions/1d400397-2af8-438c-a9cc-788b715bf58c

import Definitions.hex_e9.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DeterminantGeneric
import Definitions.hex_39.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliTwoByTwo
import Definitions.hex_b8.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QRadialDecompositionOfPieces
import Definitions.hex_bb.hex_da.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnTPres
import Definitions.hex_4c.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialDecompositionSpectralOfBranching
import Theorems.hex_09.hex_9a.Thm_Formalism_FourierDecayAlt_P_capelli_two_by_two
import Theorems.hex_f8.hex_a0.Thm_Formalism_FourierDecayAlt_P_contractions_covariant
import Theorems.hex_2e.hex_5f.Thm_Formalism_FourierDecayAlt_P_q_radial_decomposition_of_pieces
import Theorems.hex_62.hex_15.Thm_Formalism_FourierDecayAlt_P_right_type_action
import Theorems.hex_7a.hex_c1.Thm_Formalism_FourierDecayAlt_P_second_contraction_adapted
import Theorems.hex_2b.hex_08.Thm_qnTPres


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
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Branching → RadialDecompositionSpectral := fun hB =>
  q_radial_decomposition_of_pieces second_contraction_adapted contractions_covariant capelli_two_by_two
    right_type_action hB qnTPres
end Formalism.FourierDecayAlt.P
