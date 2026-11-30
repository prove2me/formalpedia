-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_O_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:01.140357+00:00
-- url     : https://prove2.me/submissions/f36f1c8a-7ca9-4b5c-92a2-e070c5b2c472

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_e7.hex_51.Thm_Formalism_MainNotions_G_TopChoiceBounds_addOrderOf_pos_shift
import Theorems.hex_65.hex_0d.Thm_Formalism_MainNotions_G_TopChoiceBounds_vertex_count_eq_card_tops
import Theorems.hex_db.hex_05.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_chain
import Theorems.hex_b3.hex_9c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_logb_le
import Theorems.hex_a0.hex_51.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_nN
import Theorems.hex_05.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_a
import Theorems.hex_d6.hex_52.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_cand
import Theorems.hex_4e.hex_57.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_good
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a2.hex_4c.Thm_Formalism_MainNotions_J_delta1_le_one
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos
import Theorems.hex_ec.hex_0a.Thm_P2M_Formalism_BasicNotions_Ranks_n_pos__21ca74dd4535


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (K : Consts) (Ce S : ℝ) (H : bt_H D L K Ce S) (p : ℕ) (hpX : (p : ℝ) < L.sc.X')
    (t0 : HH D) (ht0 : t0 ∈ VV X K (aL L) (bL L) p) :
    bt_O L X S p t0 ∧ NplusF L.sc (addOrderOf (hP D p)) ≤ 40 * (Ce * Real.log L.sc.x) * (Nv X p t0 : ℝ) := by
  obtain ⟨hp, _, hcl, hord, _⟩ := bt_cand X K _ _ p (Finset.ne_empty_of_mem ht0)
  obtain ⟨hrep, hgood⟩ := bt_good X K _ _ p ht0
  obtain ⟨hlo, hhi⟩ := H.cnt _ (topsPos D p t0) hord hgood
  rw [← vertex_count_eq_card_tops X hcl hrep] at hlo hhi
  have hS := H.forty_le_bound
  have hS0 : (0 : ℝ) ≤ S := by linarith only [hS]
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hS]
  have ha1 := bt_a L.sc
  have ha0 : 0 < L.sc.a := by linarith only [ha1]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith only [hp2]
  have hp1 : (1 : ℝ) < p := by linarith only [hp2]
  have hδ0 := J.delta1_pos L.sc
  have hδ1 := J.delta1_le_one L.sc
  have hB : L.sc.b' ≤ L.sc.a / p := by
    unfold Scale.b'
    exact div_le_div_of_nonneg_left ha0.le hp0 hpX.le
  have hn0' : (0 : ℝ) < (addOrderOf (hP D p) : ℝ) := by exact_mod_cast addOrderOf_pos_shift (hP D p)
  have hnS : (addOrderOf (hP D p) : ℝ) ≤ S := by
    refine le_trans ?_ H.n
    have hd : addOrderOf (hP D p) ∣ D.R.n := by
      have := addOrderOf_dvd_card (x := hP D p)
      rwa [D.R.card_A] at this
    exact_mod_cast Nat.le_of_dvd D.R.n_pos' hd
  have hN0 : (0 : ℝ) < (Nv X p t0 : ℝ) := lt_of_lt_of_le (div_pos (mul_pos hn0' hδ0) H.cl0) hlo
  have hN1 : (1 : ℝ) ≤ (Nv X p t0 : ℝ) := by
    have : 0 < Nv X p t0 := by exact_mod_cast hN0
    exact_mod_cast this
  have hnd : (addOrderOf (hP D p) : ℝ) * L.sc.delta1 ≤ (Nv X p t0 : ℝ) * (Ce * Real.log L.sc.x) :=
    (div_le_iff₀ H.cl0).1 hlo
  have hndS : (addOrderOf (hP D p) : ℝ) * L.sc.delta1 ≤ S * (Nv X p t0 : ℝ) := by
    have := mul_le_mul_of_nonneg_left H.cl hN0.le
    linarith only [this, hnd]
  have h40 : 40 * (addOrderOf (hP D p) : ℝ) * L.sc.delta1 ≤ 40 * S := by
    have : (addOrderOf (hP D p) : ℝ) * L.sc.delta1 ≤ S * 1 := mul_le_mul hnS hδ1 hδ0.le hS0
    linarith only [this]
  have c1 := bt_chain hS 1
  norm_num at c1
  refine ⟨⟨hp, hcl, hrep, le_trans H.b' hB, hB, hnS, hN1, by linarith only [hhi, h40, c1],
    bt_nN hδ0 hS0 hN0.le hndS H.de, by unfold NplusF; linarith only [hndS],
    by unfold NplusF; exact h40, Real.logb_nonneg hp1 ha1.le, le_trans (bt_logb_le hp2 ha1.le) H.la, ?_⟩, ?_⟩
  · refine le_trans ?_ H.Q
    unfold Qp
    exact pow_le_pow_left₀ hp0.le hpX.le _
  · unfold NplusF
    linarith only [hnd]
end Formalism.MainNotions.G.TopChoiceBounds
