-- Prove2me | solution 1 for Formalism.MainNotions.S.gap_product_le_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:46:52.063415+00:00
-- url     : https://prove2.me/submissions/84869e5f-4f3a-45f6-81f2-f2a5068b5c6e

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
theorem _root_.solution {C Cl X L lrd : ℝ} (hC : 0 ≤ C) (hX : 0 ≤ X) (hL : 1 < L) (hCl : 2 ≤ Cl) (hCl3 : 2 * C ≤ Cl)
    (h11 : lrd ≤ L / Cl) : C * X * (L + lrd) ≤ Cl * X * L := by
  have hLCl : L / Cl ≤ L := div_le_self (by linarith) (by linarith)
  have h1 : L + lrd ≤ 2 * L := by linarith
  have h2 : C * X * (L + lrd) ≤ C * X * (2 * L) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hX)
  have h3 : 2 * C * (X * L) ≤ Cl * (X * L) := mul_le_mul_of_nonneg_right hCl3 (mul_nonneg hX (by linarith))
  linarith
end Formalism.MainNotions.S
