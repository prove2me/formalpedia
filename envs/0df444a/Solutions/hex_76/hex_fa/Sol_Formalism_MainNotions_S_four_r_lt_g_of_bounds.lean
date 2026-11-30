-- Prove2me | solution 1 for Formalism.MainNotions.S.four_r_lt_g_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:50.906798+00:00
-- url     : https://prove2.me/submissions/24b64d26-a2aa-4da7-89fc-902e1a974ac0

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.S
theorem _root_.solution {k b g r : ℝ} (hk : 5 ≤ k) (hb : 1 ≤ b) (hr : r ≤ 2 * k) (hg : (k * b) ^ 8 ≤ g) : 4 * r < g := by
  have h1 : k ^ 8 ≤ (k * b) ^ 8 := pow_le_pow_left₀ (by linarith) (by nlinarith) 8
  have h7 : (5 : ℝ) ^ 7 ≤ k ^ 7 := pow_le_pow_left₀ (by norm_num) hk 7
  have h8 : k ^ 8 = k * k ^ 7 := by ring
  have h9 : k * (5 : ℝ) ^ 7 ≤ k * k ^ 7 := mul_le_mul_of_nonneg_left h7 (by linarith)
  norm_num at h9
  linarith
end Formalism.MainNotions.S
