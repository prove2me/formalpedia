-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.ccl_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:13:43.126843+00:00
-- url     : https://prove2.me/submissions/62af8192-8a4a-4562-bba9-60c28ba23389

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
theorem _root_.solution {K : Cst} {CH : ℝ} (hCH : K.TLP ≤ CH) {X : Dat} (B : Base K CH X) : (X.ccl : ℝ) ≤ X.b' := by
  have h108 : (108 : ℝ) ≤ CH := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCH
  have h := B.hsz X.k ((X.N : ℝ) * X.ccl) (by linarith [B.hk5]) (k_le_G B) (by positivity) (Nccl_le X)
  have hc0 : (0 : ℝ) ≤ X.ccl := by positivity
  have h1 : (1 : ℝ) * 1 * (1 * X.ccl) ≤ CH * X.k * ((X.N : ℝ) * X.ccl) := by
    have a1 : (1 : ℝ) ≤ CH := by linarith
    have a2 : (1 : ℝ) ≤ X.k := by linarith [B.hk5]
    have a3 : (1 : ℝ) ≤ X.N := by linarith [B.hN2]
    gcongr
  linarith
end Formalism.MainNotions.flipOneThree.Pf
