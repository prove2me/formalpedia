-- Prove2me | solution 1 for Formalism.MainNotions.S.k_ge_of_chain_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:47:06.129179+00:00
-- url     : https://prove2.me/submissions/97dd04c7-a58a-41fb-814f-93578bda12f3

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
theorem _root_.solution {k m L Cl : ℝ} (hm : 2 ≤ m) (hL : 1 < L) (hCl : 2 ≤ Cl) (H7 : Cl * (m ^ 2 * L) ≤ k) :
    m ^ 2 ≤ k ∧ L ≤ k ∧ Cl * L ≤ k := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hp : 0 < m ^ 2 * L := mul_pos (by linarith) (by linarith)
  have h1 : m ^ 2 * L ≤ Cl * (m ^ 2 * L) := by nlinarith
  have h2 : m ^ 2 ≤ m ^ 2 * L := by nlinarith
  have h3 : L ≤ m ^ 2 * L := by nlinarith
  have h4 : Cl * L ≤ Cl * (m ^ 2 * L) := mul_le_mul_of_nonneg_left h3 (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩
end Formalism.MainNotions.S
