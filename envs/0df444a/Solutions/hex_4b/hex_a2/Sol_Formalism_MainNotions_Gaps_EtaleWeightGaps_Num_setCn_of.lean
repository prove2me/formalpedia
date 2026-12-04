-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.setCn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:43:36.734005+00:00
-- url     : https://prove2.me/submissions/ee28cd43-bce9-4ac7-b7ea-86bd1ad2d830

import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
import Theorems.hex_4a.hex_6c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_two_mul_order_sq_le_length
import Theorems.hex_82.hex_08.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_A_le_kf
import Theorems.hex_77.hex_72.Thm_Formalism_BasicNotions_ParamsT_nP_ge
import Theorems.hex_5a.hex_2c.Thm_Formalism_BasicNotions_ParamsT_nW_40
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_57.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_gapM
import Theorems.hex_58.hex_ec.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_gapP
import Theorems.hex_5f.hex_e4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_isF
import Theorems.hex_70.hex_d1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_isL
import Theorems.hex_c1.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_ka_last
import Theorems.hex_a5.hex_76.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_lastM
import Theorems.hex_a3.hex_05.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_ncAt_ka
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_4c.hex_0f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_baseDegree_at_lift_index
import Theorems.hex_fd.hex_a2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_ka_le
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_67.hex_30.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_wL_le
import Theorems.hex_42.hex_5c.Thm_P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
theorem _root_.solution (B : WeightFamilies.Prov D) (hO : OPO L B) (hDom : DomAt D L D.R.m T.nWn 1000) :
    Inh.SetCn L B 10 1000 (runOf T S hZ).ka (runOf T S hZ).wL (runOf T S hZ).wF T.TO T.nP T.nWn (h0R T) := by
  have hR := rn_of T S hZ
  have hkl := two_mul_order_sq_le_length T S hZ
  have ht0 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hb := hR.b_pos
  have hAk := A_le_kf (D := D)
  have hTO1 := hR.one_le_order_alt
  have hAkb : ((D.R.f : ℝ) * D.R.r) * L.sc.b ≤ 2 * ((D.R.k : ℝ) * D.R.f) * L.sc.b :=
    mul_le_mul_of_nonneg_right hAk hb.le
  have hkfb : 0 ≤ (D.R.k : ℝ) * D.R.f * L.sc.b := by positivity
  refine ⟨rfl, (runOf T S hZ).gapP, (runOf T S hZ).gapM, le_rfl, fun τ => ?_, fun τ i h => ?_,
    fun τ i h => (runOf T S hZ).lastM _ τ i h, ?_, T.even_nP₂, T.nP_ge, T.nW_lo.2.2, ?_, T.nW_lo.1, T.split,
    (runOf T S hZ).isL, (runOf T S hZ).isF, ?_, (runOf T S hZ).T_pos, ?_, ?_, ?_, T.nW_40, ?_, ?_, hO, hDom⟩
  · rw [RunN.ncAt_ka]
    push_cast
    unfold h0R
    nlinarith [sq_nonneg (T.TO : ℝ)]
  · rw [RunN.ka_last _ τ i h]
    unfold h0R
    linarith
  · have := ka_le T S hZ
    linarith
  · unfold sizeConstantAtParamsWeight
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · rw [le_div_iff₀ (by linarith)]
    have := wL_le T S hZ
    linarith
  · rw [dm_eq T]; have := T.TO_40; omega
  · rw [dm_eq T]; exact T.TO_40
  · rw [dm_eq T]; exact T.TO_nW
  · rw [baseDegree_at_lift_index]
    have h := T.order_ge_rank_bound
    have e : g0 D = 2 * 5 ^ 4 * D.R.r := rfl
    rw [e]
    have : 2 * (2 * 5 ^ 4 * D.R.r) * 1 ≤ 2 * (2 * 5 ^ 4 * D.R.r) * (T.Dp + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [dm_eq T]; exact T.TO_11D2
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
