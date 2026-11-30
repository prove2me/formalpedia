-- Prove2me | solution 1 for Formalism.MainNotions.S.data5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:46:59.232803+00:00
-- url     : https://prove2.me/submissions/d58ebf85-e1b9-4a17-94ad-789ffb4c2651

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
import Theorems.hex_d4.hex_81.Thm_Formalism_MainNotions_S_vOne_succ
import Theorems.hex_fc.hex_4a.Thm_Formalism_MainNotions_S_isTop_iff
import Theorems.hex_63.hex_34.Thm_Formalism_MainNotions_S_uOne_last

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
variable {D : D7}
variable (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
include P
namespace Formalism.MainNotions.S
theorem _root_.solution (u : D.what₂.Word) (τ : D.what₂.Tau) (ht : ¬ IsTop D τ) :
    uOne D u τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2 := by
  have hk := D.R.m_add_three_le_k
  have hm := D.R.two_le_m
  have e : D.R.k - 1 = D.R.k - 2 + 1 := by omega
  have hv := vOne_succ τ (D.R.k - 2) (by omega)
  rw [← e] at hv
  rw [uOne_last u τ, hv, P.uk_extreme τ (by omega) (fun h => ht ((isTop_iff τ).2 h))]
  push_cast; ring
end Formalism.MainNotions.S
