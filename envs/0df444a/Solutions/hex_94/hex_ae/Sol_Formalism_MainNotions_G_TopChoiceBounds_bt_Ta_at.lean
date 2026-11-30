-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_Ta_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:45.646135+00:00
-- url     : https://prove2.me/submissions/eba0e771-9a14-41e3-9ed0-ec5eef0bc217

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
import Theorems.hex_67.hex_a0.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_sum_by_prime
import Theorems.hex_9c.hex_ee.Thm_Formalism_MainNotions_G_TopChoiceBounds_tauP_nonneg
import Theorems.hex_46.hex_a2.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_tau_pt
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
open Classical
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (K : Consts) (C : ℝ) (hC : 0 ≤ C) (hM : CornerGLContinuity.MertensBound D)
    (hF : ∀ w, L.tau w = tauP X K (aL L) (bL L) (D.what₂.places.resChar w)) (hT : CornerGLContinuity.CutSizes D L X K C)
    (hNB : ∀ p t0, t0 ∈ VV X K (aL L) (bL L) p → 1 ≤ (Nv X p t0 : ℝ) * (L.sc.a / p)) :
    CornerGLContinuity.WeightSumBound D L (4 * (2 * C + 1)) (2 * (C * D.R.f * (D.R.k : ℝ) ^ 2 * Real.log L.sc.a * (⌈L.sc.X'⌉₊ : ℝ))) := by
  unfold CornerGLContinuity.WeightSumBound
  have ha1 := bt_a L.sc
  have ha0 : 0 < L.sc.a := lt_trans one_pos ha1
  have hla0 : 0 ≤ Real.log L.sc.a := Real.log_nonneg ha1.le
  have hX1 : (1 : ℝ) ≤ L.sc.X' := by
    unfold Scale.X'
    exact Real.one_le_exp (Real.rpow_nonneg (lt_trans one_pos L.sc.one_lt_alt).le _)
  set A : ℝ := C * D.R.f * (D.R.k : ℝ) ^ 2 * Real.log L.sc.a with hA
  set Bc : ℝ := (2 * C + 1) * D.R.m * (D.host.TT.card : ℝ) * L.sc.a with hBc
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ Bc := by rw [hBc]; positivity
  set P' : Finset ℕ := (Finset.range ⌈L.sc.X'⌉₊).filter Nat.Prime with hP'
  have s1 : ∑ w ∈ L.supp, SizeData₂.sz w (L.tau w) = 2 * ∑ w ∈ L.supp, SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) *
      tauP X K (aL L) (bL L) (D.what₂.places.resChar w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold SizeData₂.sz
    rw [hF w]
    ring
  have s2 := bt_sum_by_prime L.supp (fun p => tauP X K (aL L) (bL L) p) (fun p => tauP_nonneg X K _ _ p)
  have hf0 : ∀ p : ℕ, 0 ≤ A + Bc * (Real.log p / p) := fun p =>
    add_nonneg hA0 (mul_nonneg hB0 (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)))
  have hpt : ∀ p : ℕ, Real.log p * tauP X K (aL L) (bL L) p ≤ if p ∈ P' then A + Bc * (Real.log p / p) else 0 := by
    intro p
    by_cases hne : VV X K (aL L) (bL L) p = ∅
    · have : tauP X K (aL L) (bL L) p = 0 := by unfold tauP; rw [if_pos hne]
      rw [this, mul_zero]
      split_ifs
      · exact hf0 p
      · exact le_refl _
    · obtain ⟨hp, hpX, _, _, _⟩ := bt_cand X K _ _ p hne
      have hm : p ∈ P' := by
        rw [hP', Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_ceil.2 hpX, hp⟩
      rw [if_pos hm]
      exact bt_tau_pt X K C hC hT hNB p hne
  have s3 : ∑ p ∈ L.supp.image D.what₂.places.resChar, Real.log (p : ℝ) * tauP X K (aL L) (bL L) p ≤
      ∑ p ∈ P', (A + Bc * (Real.log p / p)) := by
    refine le_trans (Finset.sum_le_sum fun p _ => hpt p) ?_
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => hf0 p)
  have s4 : ∑ p ∈ P', (A + Bc * (Real.log p / p)) ≤ (⌈L.sc.X'⌉₊ : ℝ) * A + Bc * (2 * Real.log L.sc.X') := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have c1 : (P'.card : ℝ) ≤ (⌈L.sc.X'⌉₊ : ℝ) := by
      have := Finset.card_filter_le (Finset.range ⌈L.sc.X'⌉₊) Nat.Prime
      rw [Finset.card_range] at this
      exact_mod_cast this
    exact add_le_add (mul_le_mul_of_nonneg_right c1 hA0) (mul_le_mul_of_nonneg_left (hM L.sc.X' hX1) hB0)
  rw [s1]
  have e : 4 * (2 * C + 1) * D.R.m * (D.host.TT.card : ℝ) * L.sc.a * Real.log L.sc.X' = 2 * (Bc * (2 * Real.log L.sc.X')) := by
    rw [hBc]; ring
  rw [e]
  linarith only [s2, s3, s4]
end Formalism.MainNotions.G.TopChoiceBounds
