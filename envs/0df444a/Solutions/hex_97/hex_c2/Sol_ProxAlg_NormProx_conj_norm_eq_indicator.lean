-- Prove2me | solution 1 for ProxAlg.NormProx.conj_norm_eq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:54.510167+00:00
-- url     : https://prove2.me/submissions/dc455f12-0ec8-4be7-b788-6563b76b852e

import Mathlib
import Definitions.hex_60.hex_df.Def_MoreauProx_Decomposition_ConvexDuality
import Definitions.hex_4f.hex_b4.Def_MoreauProx_Decomposition_Cones
import Definitions.hex_b0.hex_1b.Def_ProxAlg_NormProx_Basic

open MoreauProx.Decomposition ProxAlg.NormProx
open scoped InnerProductSpace

theorem solution {n : ℕ} (N : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (hN : IsNorm N) :
    conj (normFun N) = indicator (dualBall N) := by
  funext y
  have hdual : y ∈ dualBall N ↔ ∀ x, N x ≤ 1 → ⟪y, x⟫_ℝ ≤ 1 := by
    simp only [dualBall, Set.mem_ofPred_eq, dualNorm, sSup_le_iff, Set.forall_mem_image,
      ← EReal.coe_one, EReal.coe_le_coe_iff]
  change (⨆ x, ((⟪x, y⟫_ℝ - N x : ℝ) : EReal)) = indicator (dualBall N) y
  unfold indicator
  split
  · next hy =>
      apply le_antisymm
      · refine iSup_le fun x => EReal.coe_nonpos.mpr (sub_nonpos.mpr ?_)
        by_cases hx : N x = 0
        · rw [hN.eq_zero_of_eq_zero x hx, inner_zero_left, map_zero]
        have hp : 0 < N x := lt_of_le_of_ne (apply_nonneg N x) (Ne.symm hx)
        have hu : N ((N x)⁻¹ • x) ≤ 1 := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hx]
        have hb := hdual.mp hy _ hu
        rwa [real_inner_smul_right, inv_mul_le_iff₀ hp, mul_one, real_inner_comm] at hb
      · refine le_iSup_of_le 0 ?_
        simp
  · next hy =>
      rw [hdual] at hy
      push Not at hy
      obtain ⟨x, hx, hxy⟩ := hy
      have hg : 0 < ⟪y, x⟫_ℝ - N x := sub_pos.mpr (hx.trans_lt hxy)
      apply (EReal.eq_top_iff_forall_lt _).mpr
      intro r
      let t := (|r| + 1) / (⟪y, x⟫_ℝ - N x)
      have ht : 0 ≤ t := div_nonneg (by positivity) hg.le
      refine lt_iSup_iff.mpr ⟨t • x, EReal.coe_lt_coe ?_⟩
      rw [real_inner_smul_left, real_inner_comm y x, map_smul_eq_mul,
        Real.norm_of_nonneg ht, ← mul_sub]
      unfold t
      rw [div_mul_cancel₀ _ hg.ne']
      exact (le_abs_self r).trans_lt (lt_add_one _)
