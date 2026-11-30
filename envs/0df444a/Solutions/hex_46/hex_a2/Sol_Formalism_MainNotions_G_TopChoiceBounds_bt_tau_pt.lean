-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_tau_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:52.107147+00:00
-- url     : https://prove2.me/submissions/61c99ba4-5ed2-428c-bfe8-36826fcb3d9c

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
import Theorems.hex_05.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_a
import Theorems.hex_d6.hex_52.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_cand
import Theorems.hex_b6.hex_0e.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_sumNv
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (K : Consts) (C : ℝ) (hC : 0 ≤ C) (hT : CornerGLContinuity.CutSizes D L X K C)
    (hNB : ∀ p t0, t0 ∈ VV X K (aL L) (bL L) p → 1 ≤ (Nv X p t0 : ℝ) * (L.sc.a / p)) (p : ℕ)
    (hne : VV X K (aL L) (bL L) p ≠ ∅) :
    Real.log p * tauP X K (aL L) (bL L) p ≤ C * D.R.f * (D.R.k : ℝ) ^ 2 * Real.log L.sc.a +
      (2 * C + 1) * D.R.m * (D.host.TT.card : ℝ) * L.sc.a * (Real.log p / p) := by
  classical
  obtain ⟨hp, hpX, _, _, _⟩ := bt_cand X K _ _ p hne
  obtain ⟨h1, h2⟩ := hT p hpX
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith only [hp1]
  have hlp : 0 < Real.log p := Real.log_pos hp1
  have ha0 : 0 < L.sc.a := lt_trans one_pos (bt_a L.sc)
  unfold tauP
  rw [if_neg hne]
  have e1 : ∑ t0 ∈ VV X K (aL L) (bL L) p,
      (D.R.m : ℝ) * ((⌈tv X K (aL L) (bL L) p t0⌉₊ : ℝ) + (Dp K L p : ℝ) + 1) ≤
      ∑ t0 ∈ VV X K (aL L) (bL L) p, (D.R.m : ℝ) * ((2 * C + 1) * (L.sc.a / p)) * (Nv X p t0 : ℝ) := by
    refine Finset.sum_le_sum fun t0 ht0 => ?_
    obtain ⟨a1, a2⟩ := h1 t0 ht0
    have a3 := hNB p t0 ht0
    have e : C * (Nv X p t0 : ℝ) * L.sc.a / (p : ℝ) = C * ((Nv X p t0 : ℝ) * (L.sc.a / p)) := by ring
    rw [e] at a1 a2
    have : (⌈tv X K (aL L) (bL L) p t0⌉₊ : ℝ) + (Dp K L p : ℝ) + 1 ≤ (2 * C + 1) * (L.sc.a / p) * (Nv X p t0 : ℝ) := by
      linarith only [a1, a2, a3]
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) D.R.m)
    linarith only [this]
  have e1' : ∑ t0 ∈ VV X K (aL L) (bL L) p,
      (D.R.m : ℝ) * ((⌈tv X K (aL L) (bL L) p t0⌉₊ : ℝ) + (Dp K L p : ℝ) + 1) ≤
      (D.R.m : ℝ) * ((2 * C + 1) * (L.sc.a / p)) * ∑ t0 ∈ VV X K (aL L) (bL L) p, (Nv X p t0 : ℝ) := by
    rw [Finset.mul_sum]
    exact e1
  have e2 := bt_sumNv X p (VV X K (aL L) (bL L) p)
  have e3 : (D.R.m : ℝ) * ((2 * C + 1) * (L.sc.a / p)) * ∑ t0 ∈ VV X K (aL L) (bL L) p, (Nv X p t0 : ℝ) ≤
      (D.R.m : ℝ) * ((2 * C + 1) * (L.sc.a / p)) * (D.host.TT.card : ℝ) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have e4 := h2 hne
  have e5 : Real.log p * Real.logb p L.sc.a = Real.log L.sc.a := by
    unfold Real.logb
    field_simp
  have e6 := mul_le_mul_of_nonneg_left (add_le_add e4 (le_trans e1' e3)) hlp.le
  refine le_trans e6 (le_of_eq ?_)
  rw [mul_add]
  congr 1
  · rw [← e5]; ring
  · ring
end Formalism.MainNotions.G.TopChoiceBounds
