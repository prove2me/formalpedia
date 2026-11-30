-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.eps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:13:43.149136+00:00
-- url     : https://prove2.me/submissions/6f4d244f-ca25-4902-be61-05504c7014d9

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Theorems.hex_48.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_k_le_G
import Theorems.hex_a7.hex_6c.Thm_Formalism_MainNotions_flipOneThree_Pf_Nccl_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} {CH : ℝ} (hCH : K.TLP ≤ CH) {X : Dat} (B : Base K CH X) :
    12 * (X.N : ℝ) * X.k * X.ccl / X.b' ≤ 1 / 9 := by
  have hb : 0 < X.b' := by linarith [B.hb8]
  have h108 : (108 : ℝ) ≤ CH := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCH
  have h := B.hsz X.k ((X.N : ℝ) * X.ccl) (by linarith [B.hk5]) (k_le_G B) (by positivity) (Nccl_le X)
  have h0 : (0 : ℝ) ≤ X.k * ((X.N : ℝ) * X.ccl) := mul_nonneg (by linarith [B.hk5]) (by positivity)
  have h1 : 108 * (X.k * ((X.N : ℝ) * X.ccl)) ≤ CH * (X.k * ((X.N : ℝ) * X.ccl)) :=
    mul_le_mul_of_nonneg_right h108 h0
  rw [div_le_iff₀ hb]
  linarith
end Formalism.MainNotions.flipOneThree.Pf
