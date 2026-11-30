-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_II
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:43:31.865307+00:00
-- url     : https://prove2.me/submissions/c1631388-9437-4902-a2a3-9c7415b4ff94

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
import Theorems.hex_65.hex_9e.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_real_tII
import Theorems.hex_5f.hex_be.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_real_DII
import Theorems.hex_3f.hex_58.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_real_NE
import Theorems.hex_8c.hex_dc.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_fin
import Theorems.hex_82.hex_c4.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_div_le_div_of_le
import Theorems.hex_5a.hex_1c.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_rpow_neg_le_div
import Theorems.hex_05.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_a
import Theorems.hex_2e.hex_a8.Thm_Formalism_MainNotions_G_TopChoiceBounds_pow_sum_le_pow_eight
import Theorems.hex_8a.hex_58.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_le_of_density_bounds
import Theorems.hex_81.hex_39.Thm_Formalism_MainNotions_G_TopChoiceBounds_one_le_first_length_at_scale
import Theorems.hex_d9.hex_ea.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_k
import Theorems.hex_e7.hex_4c.Thm_Formalism_MainNotions_G_TopChoiceBounds_initial_constant_bounds
import Theorems.hex_f0.hex_13.Thm_Formalism_MainNotions_G_TopChoiceBounds_vertex_density_lower_bound
import Theorems.hex_ff.hex_c5.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_NB
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos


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
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce S Ce9 : ℝ) (H : bt_H D L K Ce S) (h90 : 0 ≤ Ce9) (p : ℕ)
    (t0 : HH D) (O : bt_O L X S p t0)
    (hNC : NplusF L.sc (addOrderOf (hP D p)) ≤ 40 * (Ce * Real.log L.sc.x) * (Nv X p t0 : ℝ))
    (hpp : (p : ℝ) < L.sc.p0 D.R.k) :
    ((⌈tIIf K L p (addOrderOf (hP D p)) (Nv X p t0)⌉₊ : ℕ) : ℝ) ≤
        bt_C K (rG L.sc) Ce9 * ((Nv X p t0 : ℝ) * (L.sc.a / p)) ∧
      (DIIf K L p (addOrderOf (hP D p)) : ℝ) ≤ bt_C K (rG L.sc) Ce9 * ((Nv X p t0 : ℝ) * (L.sc.a / p)) := by
  obtain ⟨hLa0, _, _, htII, hDII, _, _, hDI, htI1, htI2, _, _, _, _, _⟩ := hK
  have hS := H.forty_le_bound
  have hS0 : (0 : ℝ) ≤ S := by linarith only [hS]
  have ha1 := bt_a L.sc
  have ha0 : 0 < L.sc.a := by linarith only [ha1]
  have hr0 : (0 : ℝ) ≤ (rG L.sc : ℝ) := Nat.cast_nonneg _
  have hk5 := bt_k D
  have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by linarith only [hk5]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast O.hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith only [hp2]
  have hN0 : (0 : ℝ) ≤ (Nv X p t0 : ℝ) := by linarith only [O.N1]
  have hN11 : (1 : ℝ) ≤ (N1 L.sc : ℝ) := by
    have : 1 ≤ N1 L.sc := by unfold N1 orbitWindowCount; omega
    exact_mod_cast this
  have hLaN : 0 ≤ La K L.sc := by
    unfold La
    exact mul_nonneg (mul_nonneg hLa0 (by positivity)) (Real.log_nonneg ha1.le)
  have hLak : La K L.sc ≤ D.R.k := le_trans (le_mul_of_one_le_left hLaN hN11) H.La
  obtain ⟨hc0n, hc00, hcG0⟩ := initial_constant_bounds K Ce S H
  have A5 := vertex_density_lower_bound X K Ce S H p t0 O
  have hNB := bt_NB X S hS p t0 O
  have hX0 : 0 < L.sc.X' := by unfold Scale.X'; positivity
  have hQ0 : 0 ≤ Qp L.sc p := by unfold Qp; positivity
  have p2 : S ^ 2 ≤ S ^ 20 := pow_le_pow_right₀ (by linarith only [hS]) (by norm_num)
  have A4 : (D.R.k : ℝ) * Qp L.sc p ≤ L.sc.a / p := by
    have : (D.R.k : ℝ) * Qp L.sc p ≤ S * S := mul_le_mul H.k O.Q hQ0 hS0
    have e : S * S = S ^ 2 := by ring
    linarith only [this, e, p2, O.SB]
  have hN1S : (N1 L.sc : ℝ) ≤ S := le_trans H.N1 H.cl
  have hNp0 : 0 ≤ NplusF L.sc (addOrderOf (hP D p)) := by
    unfold NplusF
    have := J.delta1_pos L.sc
    positivity
  have hrC : 0 ≤ K.tII * (rG L.sc : ℝ) := mul_nonneg htII hr0
  constructor
  · refine bt_fin (c1 := 6 * K.tII * (rG L.sc : ℝ) + 2 * (rG L.sc : ℝ)) (by linarith only [hrC, hr0])
      (by unfold bt_C; linarith only [hr0, hDII, htI1, htI2, hDI, h90]) hNB ?_
    unfold tIIf
    exact bt_real_tII htII hr0 hN0 (mul_div_le_div_of_le ha0 hp0 hk0 hLak)
      (mul_rpow_neg_le_div ha0 (by linarith only [hp2]) (one_le_first_length_at_scale D L.sc (by linarith only [hp2]) (by linarith only [hk5])))
      (by linarith only [hc0n, O.bB]) A4 A5
  · unfold DIIf
    refine bt_fin (c1 := K.DII + 3 * (rG L.sc : ℝ)) (by linarith only [hDII, hr0])
      (by unfold bt_C; linarith only [hr0, hrC, htI1, htI2, hDI, h90]) hNB ?_
    refine bt_real_DII hDII hr0 ?_ A5 ?_
    · exact bt_real_NE hS hN0 O.Np hNp0 (by positivity)
        (pow_sum_le_pow_eight hS (by positivity) hN1S hr0 H.r hk0.le H.k) O.lb0 O.lb O.SB
    · exact mul_le_of_density_bounds H.cl0 hN0 ha0 hX0 hp0 hpp hNC hc0n hc00 H.pX
end Formalism.MainNotions.G.TopChoiceBounds
