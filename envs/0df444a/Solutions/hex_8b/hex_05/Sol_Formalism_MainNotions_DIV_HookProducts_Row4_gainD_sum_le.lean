-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.Row4.gainD_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:02:08.766887+00:00
-- url     : https://prove2.me/submissions/a1d8fd1c-6d31-4e8f-926b-d43b7ef9d114

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_43.hex_3d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_CardLiftsEq
import Theorems.hex_41.hex_c0.Thm_Formalism_MainNotions_DIV_HookProducts_Row4_card_lifts_eq
import Theorems.hex_b6.hex_21.Thm_Formalism_G0_TopsCount_a_nonneg
import Theorems.hex_0c.hex_3a.Thm_Formalism_MainNotions_AuxBlock8_Pf_gain_bounds
import Theorems.hex_84.hex_b9.Thm_Formalism_MainNotions_AuxBlock8_Pf_inWin_sizeData
import Theorems.hex_53.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_nonneg
import Theorems.hex_0c.hex_e0.Thm_Formalism_MainNotions_WeightDegreeSizes_gain_above


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.DIV.HookProducts.Row4
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg)
    (hF : ∀ w, ParametersFill X K w) (w : D.what₂.places.Pl) :
    ∑ j ∈ SizeData₂.lifts D, L.gainD j w ≤ gB L (D.what₂.places.resChar w) := by
  have hp := D.what₂.places.resChar_prime w
  have ha := Formalism.MainNotions.DIV.Proofs.HHParts.a_nonneg L
  unfold gB
  split_ifs with hX
  · have hS : ∀ j ∈ SizeData₂.lifts D, L.gainD j w ≤ 4 * (D.host.TT.card : ℝ) * L.sc.a / (D.what₂.places.resChar w : ℝ) := by
      intro j hj
      have hR : 0 ≤ 4 * (D.host.TT.card : ℝ) * L.sc.a / (D.what₂.places.resChar w : ℝ) := by positivity
      unfold SizeData₂.gainD
      split_ifs
      · exact hR
      by_cases hs : w ∈ L.supp
      swap
      · rw [L.gain_supp j w hs]; exact hR
      by_cases hin : IsResidueClassZero D (D.what₂.places.resChar w) ∨ IsSg D (D.what₂.places.resChar w)
      swap
      · rw [(L.not_inert w (fun h => hin (Or.inr h)) (fun h => hin (Or.inl h))).1 j]; exact hR
      rw [(hF w).2.2.2.1 hs hin j hj]
      exact (Formalism.MainNotions.AuxBlock8.Pf.gain_bounds P X K hK _ _ (Formalism.MainNotions.AuxBlock8.Pf.inWin_sizeData L) _ hp j hj).2
    refine le_trans (Finset.sum_le_sum hS) ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_lifts_eq]
  · have hz : ∀ j ∈ SizeData₂.lifts D, L.gainD j w = 0 := by
      intro j hj
      unfold SizeData₂.gainD
      split_ifs
      · rfl
      · exact gain_above X K hF j hj w (not_le.mp hX)
    rw [Finset.sum_eq_zero hz]
end Formalism.MainNotions.DIV.HookProducts.Row4
