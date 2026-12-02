-- Prove2me | solution 1 for DeGiorgi.exists_lt_one_ball_of_tsupport_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:10.621795+00:00
-- url     : https://prove2.me/submissions/3217ecc6-bfe3-4b3d-bdb0-5d9659cab9ef

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_00.hex_5e.Thm_DeGiorgi_hasCompactSupport_of_tsupport_subset_ball
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {η : E → ℝ} {s : ℝ}
    (hs : 0 < s)
    (_hs1 : s ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < s ∧ tsupport η ⊆ Metric.ball (0 : E) ρ := by
  classical
  let K : Set E := tsupport η
  by_cases hK_empty : K = ∅
  · refine ⟨s / 2, by positivity, by linarith, ?_⟩
    simp [K, hK_empty]
  · have hK_compact : IsCompact K := by
      simpa [K] using (hasCompactSupport_of_tsupport_subset_ball (f := η) hη_sub_ball).isCompact
    have hK_nonempty : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    let S : Set ℝ := (fun x : E => ‖x‖) '' K
    have hS_compact : IsCompact S := by
      simpa [S] using hK_compact.image_of_continuousOn continuous_norm.continuousOn
    have hS_nonempty : S.Nonempty := by
      rcases hK_nonempty with ⟨x, hx⟩
      exact ⟨‖x‖, ⟨x, hx, rfl⟩⟩
    obtain ⟨M, hMgreatest⟩ := hS_compact.exists_isGreatest hS_nonempty
    obtain ⟨xM, hxMK, hxMnorm⟩ := hMgreatest.1
    have hM_lt_s : M < s := by
      have hxM_ball : xM ∈ Metric.ball (0 : E) s := hη_sub_ball hxMK
      simpa [hxMnorm, Metric.mem_ball, dist_zero_right] using hxM_ball
    let ρ : ℝ := (M + s) / 2
    refine ⟨ρ, ?_, ?_, ?_⟩
    · dsimp [ρ]
      have hM_nonneg : 0 ≤ M := by
        rcases hK_nonempty with ⟨x, hx⟩
        have hxS : ‖x‖ ∈ S := ⟨x, hx, rfl⟩
        exact le_trans (norm_nonneg _) (hMgreatest.2 hxS)
      linarith
    · dsimp [ρ]
      linarith
    · intro x hxK
      have hxS : ‖x‖ ∈ S := ⟨x, hxK, rfl⟩
      have hnorm_le : ‖x‖ ≤ M := hMgreatest.2 hxS
      have hnorm_lt_ρ : ‖x‖ < ρ := by
        dsimp [ρ]
        linarith
      simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt_ρ
end DeGiorgi
