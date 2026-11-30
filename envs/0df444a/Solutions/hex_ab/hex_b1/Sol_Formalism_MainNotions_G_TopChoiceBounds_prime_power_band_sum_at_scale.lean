-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.prime_power_band_sum_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:57:43.545144+00:00
-- url     : https://prove2.me/submissions/c47e04c8-0501-46c0-b368-34ebc84ec0aa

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
import Theorems.hex_c8.hex_c1.Thm_Formalism_MainNotions_G_TopChoiceBounds_prime_power_band_log_sum_le_log_sq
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
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {D : D7} (L : SizeData₂ D) (r : ℝ) (hρ : r ≤ L.sc.x ^ (-2 : ℝ)) (hK : SizeK L)
    (h2 : 2 ≤ L.sc.x) (h12 : 12 ≤ L.sc.x ^ (1 - 2 * L.sc.eps / 3)) (Pd : ℕ → Prop) {hd : DecidablePred Pd}
    (hP : ∀ p : ℕ, Pd p → p.Prime ∧ L.sc.p0 D.R.k ≤ (p : ℝ) ∧ (p : ℝ) < L.sc.X' ∧
      ∃ d : ℕ, 1 ≤ d ∧ L.sc.X' * (1 - r) ≤ (p : ℝ) ^ d ∧ (p : ℝ) ^ d ≤ L.sc.X' * (1 + r)) :
    ∑ p ∈ (Finset.range ⌈L.sc.X'⌉₊).filter Pd, Real.log p / p ≤ L.sc.x ^ (-1 : ℝ) := by
  set x := L.sc.x with hxdef
  set ε := L.sc.eps with hεdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hε : 0 < ε := L.sc.eps_pos
  have hxm1 : 0 ≤ x ^ (-1 : ℝ) := Real.rpow_nonneg hx0.le _
  rcases lt_or_ge r 0 with hneg | hρ0
  · have hX0 : 0 < L.sc.X' := by unfold Scale.X'; exact Real.exp_pos _
    rw [Finset.sum_eq_zero]
    · exact hxm1
    · intro p hp
      exfalso
      obtain ⟨_, _, _, d, _, e1, e2⟩ := hP p (Finset.mem_filter.1 hp).2
      nlinarith
  · have hlX : Real.log L.sc.X' = x ^ (ε / 3) := by unfold Scale.X'; exact Real.log_exp _
    have hB1 : 1 ≤ x ^ (ε / 3) := Real.one_le_rpow hx1 (by positivity)
    have hX1 : 1 ≤ L.sc.X' := by
      unfold Scale.X'
      exact Real.one_le_exp (Real.rpow_nonneg hx0.le _)
    have hx2 : x ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hx0.le, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2
      rw [this]
      nlinarith
    have hk1 : (1 : ℝ) ≤ D.R.k := by
      have h0 : (0 : ℝ) < D.R.k := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hK.1
      have : 0 < D.R.k := by exact_mod_cast h0
      exact_mod_cast this
    have hp0 : x ^ (2 : ℝ) ≤ L.sc.p0 D.R.k := by
      show x ^ (2 : ℝ) ≤ (D.R.k : ℝ) ^ 2 * x ^ Scale.A
      have hA : x ^ (2 : ℝ) ≤ x ^ Scale.A := Real.rpow_le_rpow_of_exponent_le hx1 (by unfold Scale.A; norm_num)
      have hk2 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ 2 := one_le_pow₀ hk1
      have hA0 : 0 ≤ x ^ Scale.A := Real.rpow_nonneg hx0.le _
      calc x ^ (2 : ℝ) ≤ x ^ Scale.A := hA
        _ = 1 * x ^ Scale.A := (one_mul _).symm
        _ ≤ (D.R.k : ℝ) ^ 2 * x ^ Scale.A := mul_le_mul_of_nonneg_right hk2 hA0
    have hx22 : 1 ≤ x ^ (2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hp01 : 1 ≤ L.sc.p0 D.R.k := le_trans hx22 hp0
    have hinv : 1 / L.sc.p0 D.R.k ≤ x ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hx0.le, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) hp0
    have hb := prime_power_band_log_sum_le_log_sq L.sc.X' r (L.sc.p0 D.R.k) hX1 hρ0 (by linarith) hp01
      ((Finset.range ⌈L.sc.X'⌉₊).filter Pd)
      (fun p hp => hP p (Finset.mem_filter.1 hp).2)
    refine le_trans hb ?_
    rw [hlX]
    set B := x ^ (ε / 3) with hB
    have hm2 : 0 ≤ x ^ (-2 : ℝ) := Real.rpow_nonneg hx0.le _
    have s1 : (1 + 2 * B) * (B * (3 * r + 1 / L.sc.p0 D.R.k)) ≤ (3 * B) * (B * (4 * x ^ (-2 : ℝ))) := by
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine le_trans s1 ?_
    have e : x ^ (-1 : ℝ) = x ^ (1 - 2 * ε / 3) * (B * B * x ^ (-2 : ℝ)) := by
      rw [hB, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    rw [e]
    have : 3 * B * (B * (4 * x ^ (-2 : ℝ))) = 12 * (B * B * x ^ (-2 : ℝ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h12 (by positivity)
end Formalism.MainNotions.G.TopChoiceBounds
