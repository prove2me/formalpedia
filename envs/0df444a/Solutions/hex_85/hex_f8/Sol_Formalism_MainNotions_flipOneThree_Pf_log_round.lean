-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.log_round
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:58.329221+00:00
-- url     : https://prove2.me/submissions/4506e6ed-2203-4860-9e0a-e017cb517cb9

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Theorems.hex_cc.hex_7f.Thm_Formalism_MainNotions_flipOneThree_Pf_two_hundred_le_radius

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
theorem _root_.solution {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) :
    Real.log X.ar ≤ Real.log X.a ∧ Real.log X.a ≤ Real.log X.ar + 1 / 200 := by
  have h200 := two_hundred_le_radius B
  have har : 0 < X.ar := by linarith
  have ha : (0 : ℝ) < X.a := by linarith [B.haa]
  refine ⟨Real.log_le_log har B.haa, ?_⟩
  have h1 : Real.log ((X.a : ℝ) / X.ar) = Real.log X.a - Real.log X.ar := Real.log_div ha.ne' har.ne'
  have h2 := Real.log_le_sub_one_of_pos (div_pos ha har)
  have h3 : (X.a : ℝ) / X.ar - 1 ≤ 1 / 200 := by
    have : (X.a : ℝ) / X.ar ≤ 1 + 1 / 200 := by
      rw [div_le_iff₀ har]
      linarith [B.haa1]
    linarith
  linarith
end Formalism.MainNotions.flipOneThree.Pf
