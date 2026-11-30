-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx7.kappa_commute_l0
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:40:05.006258+00:00
-- url     : https://prove2.me/submissions/843bcb7a-58c7-49e0-abd3-149ead188943

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_28.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingConstantEqNablaStar
import Definitions.hex_39.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedSumDifferenceIdentity
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_6b.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_nab
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx7
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
namespace Formalism.FourierDecayAlt.P.Mx7
theorem _root_.solution (P : Par) (f : Ty P → ℂ) (Y : ℂ) : Commute (kap P f) (l0A P Y) := by
  rw [lowering_constant_eq_shift]
  exact ((kap_comm_nab P f).neg_right).sub_right
    (((kap_comm_sc P f _).mul_right (kap_comm_sc P f _)).smul_right _)
end Formalism.FourierDecayAlt.P.Mx7
