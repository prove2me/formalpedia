-- Prove2me | solution 1 for GlobalTheory.RowChoice.rowChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:20.765962+00:00
-- url     : https://prove2.me/submissions/bb41be99-76b0-420a-b1b8-baa804a40e6e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_47.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOne
import Theorems.hex_13.hex_eb.Thm_GlobalTheory_RowChoice_per_single_inl
import Theorems.hex_df.hex_90.Thm_GlobalTheory_RowChoice_norm_ch_row
import Theorems.hex_9c.hex_74.Thm_GlobalTheory_RowChoice_le_norm_sub_one
import Theorems.hex_5f.hex_a8.Thm_GlobalTheory_RowChoice_exists_le_norm_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RowChoice
namespace GlobalTheory.RowChoice
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap U τ → ∀ b₀ ∈ U, ∃ V : Set E, IsOpen V ∧ b₀ ∈ V ∧
    V ⊆ U ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : Fin g → ℤ, n ≠ 0 → ∃ k : Fin g, ∀ b ∈ V,
    δ ≤ ‖ch n (per (τ b) (Pi.single (Sum.inl k) (1 : ℝ))) - 1‖ := by
  intro g E _ _ U τ hτ b₀ hb₀
  obtain ⟨hU, hdiff, hsieg⟩ := hτ
  obtain ⟨K, hK, hKx⟩ := exists_le_norm_mulVec (hsieg b₀ hb₀)
  set ε : ℝ := 1 / (2 * K * (g + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ b in nhds b₀, b ∈ U ∧ ∀ k j, |(τ b k j).im - (τ b₀ k j).im| < ε := by
    refine Filter.Eventually.and (hU.mem_nhds hb₀ : ∀ᶠ b in nhds b₀, b ∈ U) ?_
    rw [Filter.eventually_all]; intro k
    rw [Filter.eventually_all]; intro j
    have hc : ContinuousAt (fun b => (τ b k j).im) b₀ :=
      Complex.continuous_im.continuousAt.comp
        ((hdiff k j).differentiableAt (hU.mem_nhds hb₀)).continuousAt
    have := Metric.tendsto_nhds.mp hc ε hεpos
    simpa [Real.dist_eq] using this
  obtain ⟨V, hV, hVo, hb₀V⟩ := eventually_nhds_iff.mp hev
  refine ⟨V, hVo, hb₀V, fun b hb => (hV b hb).1, ?_⟩
  set c : ℝ := 1 / (2 * K) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨1 - Real.exp (-(2 * π * c)),
    sub_pos.mpr ((Real.exp_lt_exp.mpr (neg_neg_of_pos (by positivity))).trans_eq Real.exp_zero), ?_⟩
  intro n hn
  set x : Fin g → ℝ := fun j => (n j : ℝ) with hx
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hn
  have hx1 : 1 ≤ ‖x‖ := by
    have : 1 ≤ |(n i₀ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi₀
    exact this.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i₀)
  haveI : Nonempty (Fin g) := ⟨i₀⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun k => |((τ b₀).map Complex.im *ᵥ x) k|)
  refine ⟨k, fun b hb => ?_⟩
  set a := ((τ b₀).map Complex.im *ᵥ x) k with ha
  set s := ∑ j, (τ b k j).im * x j with hs
  have hYk : ‖x‖ ≤ K * |a| := by
    refine (hKx x).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]; exact hk i
  have hdiffb := (hV b hb).2 k
  have hclose : |s - a| ≤ g * ε * ‖x‖ := by
    have : s - a = ∑ j, ((τ b k j).im - (τ b₀ k j).im) * x j := by
      simp [hs, ha, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |((τ b k j).im - (τ b₀ k j).im) * x j| ≤ ∑ _j : Fin g, ε * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hdiffb j).le
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _) hεpos.le
      _ = g * ε * ‖x‖ := by simp [Finset.sum_const]; ring
  have hgε : (g : ℝ) * ε * K ≤ 1 / 2 := by
    have : (g : ℝ) * ε * K = g / (2 * (g + 1)) := by rw [hε]; field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  have h1 : |a| - |s| ≤ g * ε * ‖x‖ := by
    have := abs_sub_abs_le_abs_sub a s
    rw [abs_sub_comm] at this; linarith
  have h2 : K * (g * ε * ‖x‖) ≤ ‖x‖ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hgε (norm_nonneg x)]
  have h3 : K * (|a| - |s|) ≤ K * (g * ε * ‖x‖) := mul_le_mul_of_nonneg_left h1 hK.le
  rw [mul_sub] at h3
  have hcs : c ≤ |s| := by
    rw [hc, div_le_iff₀ (by positivity)]; nlinarith
  refine le_norm_sub_one ?_ hcs
  rw [per_single_inl, norm_ch_row]
end GlobalTheory.RowChoice
