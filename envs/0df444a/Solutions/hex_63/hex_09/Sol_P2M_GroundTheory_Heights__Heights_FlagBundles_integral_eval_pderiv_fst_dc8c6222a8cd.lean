-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_fst_dc8c6222a8cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:44:22.755947+00:00
-- url     : https://prove2.me/submissions/91b18a88-f5cb-420a-8d0b-97234efff3d5

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_61.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGHatIdentity
import Theorems.hex_fc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_fst_897f4d164f4a
import Theorems.hex_d9.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_fst_36f2e063636c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (P : MvPolynomial (Fin 2) ℝ) (t a b : ℝ) :
    ∫ u in a..b, eval ![u, t] (pderiv 0 P) = eval ![b, t] P - eval ![a, t] P :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_eval_fst P u t)
    ((continuous_eval_fst _ t).intervalIntegrable a b)
end GroundTheory.Heights₂.Heights.FlagBundles
