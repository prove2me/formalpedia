-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.winA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:10:39.799924+00:00
-- url     : https://prove2.me/submissions/6a1e6e55-73c4-4cd1-8de4-d90dbcd709c7

import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
import Definitions.hex_6d.hex_f9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFixedWeightFacts
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) (J : JFacts K X) :
    ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) ≤ X.a + X.a / (((X.m : ℝ) + 1) * X.Y) + 2 * X.J0 K := by
  have hk5 : (5 : ℝ) ≤ (X.m : ℝ) + 1 := B.hk5
  have hkY0 : 0 < ((X.m : ℝ) + 1) * X.Y := mul_pos (by linarith) (by linarith [B.hY])
  have e1 : X.ar / (((X.m : ℝ) + 1) * X.Y) ≤ (X.a : ℝ) / (((X.m : ℝ) + 1) * X.Y) :=
    div_le_div_of_nonneg_right B.haa hkY0.le
  push_cast
  linarith [J.uale, J.jnle, J.cj, B.haa]
end Formalism.MainNotions.flipOneThree.Pf
