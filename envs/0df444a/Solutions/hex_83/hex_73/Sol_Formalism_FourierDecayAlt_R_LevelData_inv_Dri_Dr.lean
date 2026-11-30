-- Prove2me | solution 1 for Formalism.FourierDecayAlt.R.LevelData.inv_Dri_Dr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:49:32.812701+00:00
-- url     : https://prove2.me/submissions/cc54759b-0df7-40aa-a58a-58fb36022f1d

import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Theorems.hex_3d.hex_82.Thm_Formalism_FourierDecayAlt_R_PInv_prod_mul_prod_eq_one
import Theorems.hex_9d.hex_74.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_fcomm
import Theorems.hex_fe.hex_02.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_c
import Theorems.hex_b2.hex_48.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_ci

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.PInv
open Matrix LevelData
variable {A : Type} [Ring A] [Algebra ℂ A]
variable {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.R.PInv
namespace _root_.Formalism.FourierDecayAlt.R.LevelData
theorem _root_.solution : L.Dri * L.Dr = 1 :=
  prod_mul_prod_eq_one r L.ci L.c L.ci_c (fun i j => L.inv_fcomm (L.inv_mem_ci i) (L.inv_mem_c j))
end _root_.Formalism.FourierDecayAlt.R.LevelData
end Formalism.FourierDecayAlt.R.PInv
