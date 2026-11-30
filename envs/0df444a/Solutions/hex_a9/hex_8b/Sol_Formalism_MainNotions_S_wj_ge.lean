-- Prove2me | solution 1 for Formalism.MainNotions.S.wj_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:05.396157+00:00
-- url     : https://prove2.me/submissions/cd9df784-7d78-493d-910f-9922186186c8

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
import Theorems.hex_fc.hex_4a.Thm_Formalism_MainNotions_S_isTop_iff
import Theorems.hex_64.hex_0c.Thm_P2M_Formalism_MainNotions_S_w___pos_6246db8a0cab
import Theorems.hex_9d.hex_e2.Thm_P2M_Formalism_MainNotions_S_w___le_b__3658fcbc3ad3
import Theorems.hex_37.hex_0c.Thm_P2M_Formalism_MainNotions_S_w___le_b_d69d1e90de81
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.S
theorem _root_.solution (τ : D.what₂.Tau) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) : L.sc.w'' D.R.n ≤ wj D j τ := by
  by_cases ht : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
  · obtain ⟨t, ht⟩ := (isTop_iff τ).2 ht
    have a := (L.win_top j h1 h2 τ t ht).1
    have b := L.bT_ge t
    have c := w''_le_b' L
    have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
    have d : 0 ≤ L.sc.b' / L.sc.x := div_nonneg (le_trans (w''_pos L).le c) hx.le
    linarith
  · by_cases hk : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
    · exact le_trans (w''_le_b L) (L.win_thick j h1 h2 τ hk).1
    · exact (L.win_thin j h1 h2 τ ⟨(D.eTau τ).2, ht, hk⟩).1
end Formalism.MainNotions.S
