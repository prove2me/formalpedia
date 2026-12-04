-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_flagPs_smul_f31e9d73e759
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:17.621179+00:00
-- url     : https://prove2.me/submissions/f5b61e49-92e2-4230-8711-c9d526f231a7

import Mathlib
import Definitions.hex_92.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsLine
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Theorems.hex_6f.hex_43.Thm_P2M_GroundTheory_Heights__Heights_FourB_det_flag_eval_f8bc5d8ce1ab
import Theorems.hex_e9.hex_63.Thm_P2M_GroundTheory_Heights__Heights_FourB_norm_det_sigTop_d1ab7a11e30b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open Polynomial Matrix
noncomputable section
variable {N : ℕ} (p i : ℕ) (hi : i ≤ N)
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (u : LowerPair N → ℂ) (t : ℝ) :
    flagPs N p i hi (t • u) =
      Real.log ‖((1 + (X ^ 2 : ℂ[X]) • kerPoly p i hi (lowerMatrix u)).det).eval (t : ℂ)‖ := by
  rw [flagPs, det_flag_eval, norm_mul, norm_det_sigTop, one_mul]
end GroundTheory.Heights₂.Heights.FourB
