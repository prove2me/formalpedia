-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.sharp_tops_inequality_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:21:04.26128+00:00
-- url     : https://prove2.me/submissions/7b499aff-e904-4880-9622-80dd154e7d7e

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
import Theorems.hex_82.hex_92.Thm_Formalism_MainNotions_G_TopChoiceBounds_marked_probability_bounds
import Theorems.hex_42.hex_c6.Thm_Formalism_MainNotions_G_TopChoiceBounds_delta_pow_le_rpow
import Theorems.hex_de.hex_8e.Thm_Formalism_MainNotions_G_TopChoiceBounds_marked_tile_failure_le_rpow
import Theorems.hex_c1.hex_5b.Thm_Formalism_MainNotions_G_TopChoiceBounds_binomial_tail_le_rpow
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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Lb : ℕ) (hL : L2 D L.sc ≤ Lb)
    (hn : (D.R.n : ℝ) ≤ L.sc.x ^ (hG L.sc + L.sc.eps / 8)) (hδ : L.sc.delta1 ≤ 1 / 10)
    (h3 : ∀ n' : ℕ, L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) → 3 * Gp L.sc ≤ n') :
    SharpTopsChoiceInequality D L ((Lb : ℝ) * 2 ^ Lb + 2 ^ Lb + 2) := by
  intro n' hd hx
  have hx1 := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := lt_trans one_pos hx1
  have he := L.sc.eps_pos
  have he' := L.sc.eps_lt
  have hh : 0 ≤ hG L.sc := by unfold hG; linarith
  have hδ0 := J.delta1_pos L.sc
  constructor
  · have := h3 n' hx
    have e : Gp L.sc = (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x + 5) * ((6 * rG L.sc + 1) * goodU L.sc.delta1) := rfl
    have h5 : (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x + 1) * ((6 * rG L.sc + 1) * goodU L.sc.delta1) ≤ Gp L.sc := by
      rw [e]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have hn' : (n' : ℝ) ≤ L.sc.x ^ (hG L.sc + L.sc.eps / 8) := by
      refine le_trans ?_ hn
      exact_mod_cast Nat.le_of_dvd D.R.n_pos' hd
    have hn0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
    have hX2 : 0 < L.sc.x ^ (-2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hch : ∀ k, ((L2 D L.sc).choose k : ℝ) ≤ 2 ^ Lb := by
      intro k
      have h1 : (L2 D L.sc).choose k ≤ 2 ^ (L2 D L.sc) := Nat.choose_le_two_pow _ _
      have h2 : 2 ^ (L2 D L.sc) ≤ 2 ^ Lb := Nat.pow_le_pow_right (by norm_num) hL
      exact_mod_cast h1.trans h2
    have hK := delta_pow_le_rpow L.sc
    have hK0 : 0 ≤ L.sc.delta1 ^ (KG L.sc) := pow_nonneg hδ0.le _
    have hmono : ∀ {y : ℝ}, y ≤ -2 → L.sc.x ^ y ≤ L.sc.x ^ (-2 : ℝ) :=
      fun hy => Real.rpow_le_rpow_of_exponent_le hx1.le hy

    have T1 : (L2 D L.sc : ℝ) * ((L2 D L.sc).choose (KG L.sc) : ℝ) * L.sc.delta1 ^ (KG L.sc) ≤
        ((Lb : ℝ) * 2 ^ Lb) * L.sc.x ^ (-2 : ℝ) := by
      apply mul_le_mul _ (hK.trans (hmono (by linarith))) hK0 (by positivity)
      exact mul_le_mul (by exact_mod_cast hL) (hch _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

    have T2 : (n' : ℝ) * ((L2 D L.sc).choose (KG L.sc + 1) : ℝ) * L.sc.delta1 ^ (KG L.sc + 1) ≤
        2 ^ Lb * L.sc.x ^ (-2 : ℝ) := by
      have e1 : L.sc.x ^ (hG L.sc + L.sc.eps / 8) * (L.sc.x ^ (-(hG L.sc + 2)) * L.sc.x ^ (-(L.sc.eps / 8))) =
          L.sc.x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1
        ring
      have e2 : L.sc.delta1 ^ (KG L.sc + 1) ≤ L.sc.x ^ (-(hG L.sc + 2)) * L.sc.x ^ (-(L.sc.eps / 8)) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right hK hδ0.le
      calc (n' : ℝ) * ((L2 D L.sc).choose (KG L.sc + 1) : ℝ) * L.sc.delta1 ^ (KG L.sc + 1)
          = ((L2 D L.sc).choose (KG L.sc + 1) : ℝ) * ((n' : ℝ) * L.sc.delta1 ^ (KG L.sc + 1)) := by ring
        _ ≤ 2 ^ Lb * (L.sc.x ^ (hG L.sc + L.sc.eps / 8) *
              (L.sc.x ^ (-(hG L.sc + 2)) * L.sc.x ^ (-(L.sc.eps / 8)))) := by
            apply mul_le_mul (hch _) _ (by positivity) (by positivity)
            exact mul_le_mul hn' e2 (by positivity) (by positivity)
        _ = _ := by rw [e1]
    have e3 : L.sc.x ^ (hG L.sc + L.sc.eps / 8) * L.sc.x ^ (-(hG L.sc + 3)) ≤ L.sc.x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hx0]
      apply hmono
      linarith

    have h3' := marked_tile_failure_le_rpow L.sc hδ
    have T3nn : 0 ≤ (1 - markedBound L.sc.delta1 (rG L.sc) (goodU L.sc.delta1)) ^
        (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) := by
      apply pow_nonneg
      have := (marked_probability_bounds L.sc.delta1 (rG L.sc) hδ0 hδ).2
      unfold goodU
      linarith
    have T3 : (n' : ℝ) * (1 - markedBound L.sc.delta1 (rG L.sc) (goodU L.sc.delta1)) ^
        (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) ≤ L.sc.x ^ (-2 : ℝ) :=
      le_trans (mul_le_mul hn' h3' T3nn (by positivity)) e3

    have h4' := binomial_tail_le_rpow L.sc
    have T4nn : 0 ≤ binUpper (Gp L.sc) L.sc.delta1 (N1 L.sc - 1) := by
      unfold binUpper
      apply Finset.sum_nonneg
      intro j _
      have : 0 ≤ 1 - L.sc.delta1 := by linarith [J.delta1_le_one L.sc]
      positivity
    have T4 : (n' : ℝ) * binUpper (Gp L.sc) L.sc.delta1 (N1 L.sc - 1) ≤ L.sc.x ^ (-2 : ℝ) :=
      le_trans (mul_le_mul hn' h4' T4nn (by positivity)) e3
    calc _ ≤ ((Lb : ℝ) * 2 ^ Lb) * L.sc.x ^ (-2 : ℝ) + 2 ^ Lb * L.sc.x ^ (-2 : ℝ) + L.sc.x ^ (-2 : ℝ) +
          L.sc.x ^ (-2 : ℝ) := by linarith
      _ = _ := by ring
end Formalism.MainNotions.G.TopChoiceBounds
