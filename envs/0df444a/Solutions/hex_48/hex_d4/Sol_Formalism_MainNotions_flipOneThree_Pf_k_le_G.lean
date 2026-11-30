-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.k_le_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:04:01.910185+00:00
-- url     : https://prove2.me/submissions/2069a792-dd8a-4951-b2d1-908740d2c6bb

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds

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
    X.k ≤ X.k ^ 3 * X.N * ((X.p : ℝ) ^ X.G') ^ 4 * X.Y := by
  have hk1 : (1 : ℝ) ≤ X.k := by linarith [B.hk5]
  have h1 : (1 : ℝ) ≤ X.k ^ 2 * X.N * ((X.p : ℝ) ^ X.G') ^ 4 * X.Y :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (by linarith [B.hN2])) (one_le_pow₀ B.hQ)) B.hY
  have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ X.k)
  calc X.k = X.k * 1 := by ring
    _ ≤ X.k * (X.k ^ 2 * X.N * ((X.p : ℝ) ^ X.G') ^ 4 * X.Y) := this
    _ = _ := by ring
end Formalism.MainNotions.flipOneThree.Pf
