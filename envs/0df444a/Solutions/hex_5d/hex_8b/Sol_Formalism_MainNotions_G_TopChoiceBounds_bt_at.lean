-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:53:34.150495+00:00
-- url     : https://prove2.me/submissions/2b0c7d9b-a259-4ec2-b3f7-5a0fb4c2914b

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
import Theorems.hex_5c.hex_31.Thm_Formalism_MainNotions_G_TopChoiceBounds_period_eq_addOrderOf
import Theorems.hex_05.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_a
import Theorems.hex_d6.hex_52.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_cand
import Theorems.hex_7a.hex_3b.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_O_of
import Theorems.hex_80.hex_e4.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_II
import Theorems.hex_f9.hex_39.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_I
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
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce S Ce9 : ℝ) (H : bt_H D L K Ce S) (h90 : 0 ≤ Ce9)
    (h9 : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ L.sc.a →
      (X.ep p : ℝ) ≤ Ce9 * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a) :
    CornerGLContinuity.CutSizes D L X K (bt_C K (rG L.sc) Ce9) := by
  intro p hpX
  constructor
  · intro t0 ht0
    obtain ⟨O, hNC⟩ := bt_O_of X K Ce S H p hpX t0 ht0
    have hCeq : ∀ C : ℝ, C * (Nv X p t0 : ℝ) * L.sc.a / (p : ℝ) = C * ((Nv X p t0 : ℝ) * (L.sc.a / p)) := by
      intro C; ring
    rw [hCeq]
    unfold tv Dp
    rw [period_eq_addOrderOf O.hcl]
    by_cases hpp : (p : ℝ) < L.sc.p0 D.R.k
    · rw [if_pos hpp, if_pos hpp]
      exact bt_II X K hK Ce S Ce9 H h90 p t0 O hNC hpp
    · rw [if_neg hpp, if_neg hpp]
      exact bt_I X K hK Ce S Ce9 H h90 p t0 O (not_lt.1 hpp)
  · intro hne
    obtain ⟨hp, _, _, _, _⟩ := bt_cand X K _ _ p hne
    obtain ⟨_, _, _, htII, hDII, _, _, hDI, htI1, htI2, _, _, _, _, _⟩ := hK
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hlb0 : 0 ≤ Real.logb p L.sc.a := Real.logb_nonneg hp1 (bt_a L.sc).le
    have hr0 : (0 : ℝ) ≤ (rG L.sc : ℝ) := Nat.cast_nonneg _
    have hrC : 0 ≤ K.tII * (rG L.sc : ℝ) := mul_nonneg htII hr0
    have hpa : (p : ℝ) ≤ L.sc.a := by
      have hX0 : 0 < L.sc.X' := by unfold Scale.X'; positivity
      have hb1 : 1 ≤ L.sc.b' := le_trans (one_le_pow₀ (by linarith only [H.forty_le_bound])) H.b'
      unfold Scale.b' at hb1
      have := (one_le_div hX0).1 hb1
      linarith only [this, hpX]
    refine le_trans (h9 p hp hpa) ?_
    have hle : Ce9 ≤ bt_C K (rG L.sc) Ce9 := by unfold bt_C; linarith only [hr0, hrC, hDII, htI1, htI2, hDI]
    have h3 : 0 ≤ (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a := by positivity
    have := mul_le_mul_of_nonneg_right hle h3
    linarith only [this]
end Formalism.MainNotions.G.TopChoiceBounds
