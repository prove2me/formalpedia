-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_H_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:30.105178+00:00
-- url     : https://prove2.me/submissions/8733aa3c-8f68-4c48-8dc8-802ab7f2d058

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
import Theorems.hex_7e.hex_6d.Thm_Formalism_MainNotions_G_TopChoiceBounds_master_orbit_sizes_hold
import Theorems.hex_7a.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_pos
import Theorems.hex_2e.hex_55.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_lt
import Theorems.hex_57.hex_e1.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_log_le_rpow_eventually_alt
import Theorems.hex_3f.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_const_le_rpow_eventually
import Theorems.hex_11.hex_a6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_rG
import Theorems.hex_3b.hex_6a.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_H_of
import Theorems.hex_9f.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_hG
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : ∃ Ce x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    bt_H (Fm.D x i) (Fm.L x i) Fm.GK Ce (Real.exp ((Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 2))) := by
  have he := family_eps_pos Fm
  have he2 := family_eps_lt Fm
  obtain ⟨i0⟩ := Fm.Ix_zero
  obtain ⟨hA0, hB0⟩ := master_orbit_sizes_hold (Fm.D 0 i0)
  obtain ⟨Ce, hCe, hA⟩ := hA0 (⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1) (2 + 8 * eps) (by omega) (by positivity)
  obtain ⟨xB, hB⟩ := hB0 eps he he2
  have ev := (const_le_rpow_eventually 48 (eps / 2) (by positivity)).and <| (mul_log_le_rpow_eventually_alt 26 (eps / 2) (by positivity)).and <|
    (mul_log_le_rpow_eventually_alt Ce (eps / 24) (by positivity)).and <|
    (const_le_rpow_eventually ((⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1 : ℕ) : ℝ) (eps / 2) (by positivity)).and <|
    (const_le_rpow_eventually Fm.GK.DI (eps / 2) (by positivity)).and <| (const_le_rpow_eventually Fm.GK.kappaThresholdTwo (eps / 2) (by positivity)).and <|
    (const_le_rpow_eventually (3 / 2) (eps / 4) (by positivity)).and <| (const_le_rpow_eventually Fm.GK.La (1 / 2) (by norm_num)).and <|
    (mul_log_le_rpow_eventually_alt Ce (1 / 2) (by norm_num)).and <| (mul_log_le_rpow_eventually_alt (120 * Ce) 1 (by norm_num)).and <|
    (mul_log_le_rpow_eventually_alt 37 (eps / 3) (by positivity)).and <| (Filter.eventually_ge_atTop 3).and <|
    (Filter.eventually_ge_atTop xB).and (Filter.eventually_gt_atTop Fm.x1)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 ev
  refine ⟨Ce, x0, fun x hx i => ?_⟩
  obtain ⟨n1, n2, n3, n4, n4', n4'', n5, n6, n6', n7, n8, n9, hxB, hx1⟩ := hx0 x hx
  have hX := Fm.L_x x i hx1
  have hE := Fm.L_eps x i
  refine bt_H_of (Fm.L x i) Fm.GK Fm.GK_nonneg Ce hCe (Fm.sizes x hx1 i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [bt_rG, bt_hG]
    exact hA
  · intro n' hn
    unfold Gp Scale.delta1
    rw [bt_rG, bt_hG, hX, hE]
    rw [hX, hE] at hn
    exact hB x hxB n' hn
  · rw [hX, hE]; exact n1
  · rw [hX, hE]; exact n2
  · rw [hX, hE]; exact n3
  · rw [bt_rG, hX, hE]; exact n4
  · rw [hX, hE]; exact n4'
  · rw [hX, hE]; exact n4''
  · rw [hX, hE]; exact n5
  · rw [hX]; exact n6
  · rw [hX]; exact n6'
  · rw [hX]
    rw [Real.rpow_one] at n7
    linarith only [n7]
  · rw [hX, hE]; exact n8
  · rw [hX]; exact n9
end Formalism.MainNotions.G.TopChoiceBounds
