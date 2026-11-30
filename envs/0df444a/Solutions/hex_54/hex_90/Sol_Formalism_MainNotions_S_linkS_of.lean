-- Prove2me | solution 1 for Formalism.MainNotions.S.linkS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:32.577132+00:00
-- url     : https://prove2.me/submissions/48ac9c11-7017-482e-b443-c9ab0ef9b2e9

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
import Theorems.hex_27.hex_84.Thm_Formalism_MainNotions_S_linkS_of_kudla_family
import Theorems.hex_dd.hex_d3.Thm_Formalism_MainNotions_S_half_le_CTu
import Theorems.hex_3e.hex_f2.Thm_Formalism_MainNotions_S_cYL_pos
import Theorems.hex_8a.hex_fb.Thm_Formalism_MainNotions_S_standing_hypotheses_hold_family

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
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.S
theorem _root_.solution (C0 Cres : ℝ) (n0 : ℕ) (A Cb C c7 cb7 : ℝ) (ca : AdmissibleBoundsFromSource.AdmC)
    (h1 : 1 ≤ C0) (hC : 0 ≤ C) (hA : 2 * (Fm.CYL + 1) ≤ A)
    (hCl2 : 2 ≤ sCl Fm) (hCl3 : 2 * C ≤ sCl Fm) (hca : ca.Ok (Fm.CYL + 1))
    (hGam : max ca.CE ca.CN + 1 ≤ Fm.CGam) (hRes : ResidualStandingConditions Fm)
    (hR : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ∃ X : RowsAut, PlaceDegreeData.RowsTie (Fm.D x i) X)
    (S76 : AdmissibleBoundsFromSource.PeriodFamilyStatement Fm ⟨C0, Fm.CYL + 1, 1 / 4, 3, 1 / 2, Fm.CTu⟩ ca)
    (A76 : AdmissibleBoundsFromSource.FirstFiltrationHypotheses Fm ⟨C0, Fm.CYL + 1, 1 / 4, 3, 1 / 2, Fm.CTu⟩ ca)
    (S30 : PlaceDegreeData.KudlaFamilyStatement Fm Cres n0 A Cb C c7 cb7) (A30 : PlaceDegreeData.AdmF Fm Cres) : Formalism.MainNotions.LinkS Fm C0 :=
  linkS_of_kudla_family Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 Cres n0 A Cb C c7 cb7 h1 hC hA hCl2 hCl3
    (standing_hypotheses_hold_family Fm C0 h1 hRes) hR
    (S76 ⟨h1, by have := cYL_pos Fm; linarith, by norm_num, by norm_num, by norm_num, half_le_CTu Fm hRes.2.1⟩
      hca hGam A76) S30 A30
end Formalism.MainNotions.S
