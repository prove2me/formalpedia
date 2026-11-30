-- Prove2me | solution 1 for Formalism.MainNotions.S.linkS_of_standing_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:30:56.209714+00:00
-- url     : https://prove2.me/submissions/00fe69dc-8adc-4a4f-a14f-4fd2b726dc80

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
import Theorems.hex_ff.hex_73.Thm_Formalism_MainNotions_S_size_thresholds
import Theorems.hex_23.hex_0e.Thm_Formalism_MainNotions_S_linkS_concl
import Theorems.hex_0f.hex_27.Thm_Formalism_MainNotions_S_eF_nonneg_and_le_exp_neg
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_S_cGam_pos
import Theorems.hex_08.hex_d2.Thm_Formalism_MainNotions_S_scL_eq
import Theorems.hex_cf.hex_2f.Thm_Formalism_MainNotions_S_ev_y
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and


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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.S
theorem _root_.solution (Cg cb Cu cT CT C0 c7 : ℝ) (h1 : 1 ≤ C0) (hc7 : 0 < c7)
    (hS0 : StandingHypothesesWithConstants Fm Cg cb Cu cT CT C0) (h76 : ThmSOwn Fm Cg cb Cu cT CT C0)
    (HCn : CountOwn Fm Cg cb Cu cT CT C0 c7) :
    Formalism.MainNotions.LinkS Fm C0 := by
  obtain ⟨x0, H⟩ := (hS0.and h76).and HCn
  obtain ⟨Y0, hY1, HY⟩ := size_thresholds Fm.CGam c7 C0 (cGam_pos Fm) hc7 h1
  obtain ⟨x4, hx4⟩ := ev_y Fm Y0
  refine ⟨max (Fm.x1 + 1) (max x0 x4), fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_left _ _) hx
    linarith
  have hx0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4' : x4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨⟨HS0, H76⟩, HC⟩ := H x hx0 i
  by_cases hW : Win Fm C0 x i
  · have hh := HS0 hW
    have hyY : Y0 ≤ x ^ (eps / 8) := hx4 x hx4'
    obtain ⟨hA, hB⟩ := HY _ hyY
    rw [← Fm.CGam_eq x i] at hA hB
    obtain ⟨s0, s1, s2, s3⟩ := eF_nonneg_and_le_exp_neg (Fm.L x i) C0 _ _ Cg cb Cu cT CT c7 _ h1 hc7 hh
      (le_trans hY1 hyY) (scL_eq Fm x hx1 i) hA hB
    exact ⟨_, _, _, s0, s1, s2, s3, fun _ => linkS_concl (Fm.L x i) C0 _ _ Cg cb Cu cT CT c7 h1 hh (H76 hh) HC⟩
  · exact ⟨0, 0, 0, le_rfl, (Real.exp_pos _).le, (Real.exp_pos _).le,
      by rw [Real.sqrt_zero]; exact (Real.exp_pos _).le, fun h => absurd h hW⟩
end Formalism.MainNotions.S
