-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx5.star_t21
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:03:22.667502+00:00
-- url     : https://prove2.me/submissions/9579e85a-e4c5-44df-b944-cdebbc58243f

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_28.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingConstantEqNablaStar
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_80.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx5_star_gg
import Theorems.hex_d1.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx5_star_lowering_constant
import Theorems.hex_52.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_raising_constant
import Theorems.hex_ad.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xC
import Theorems.hex_5c.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx5_star_lower_sum
import Theorems.hex_19.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx5_ggi_kap_gg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx5
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx5
theorem _root_.solution (Y : ℂ) : star (t21 P Y) = t12 P (star Y) := by
  unfold t21 t12 xA
  rw [star_add, star_mul, star_mul, star_lowering_constant, star_kap, star_gg, star_lower_sum]
  simp only [star_xC]
  rw [add_left_inj]
  rw [mul_assoc (ggA P * m0A P (star Y)), ggi_kap_gg, mul_assoc, mul_assoc, (kappa_commute_raising_constant P _ _).eq]
end Formalism.FourierDecayAlt.P.Mx5
