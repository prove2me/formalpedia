-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.two_discount_scale_convolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:04:55.483674+00:00
-- url     : https://prove2.me/submissions/0d7a0491-ed25-4884-a0d9-fb0b599bee9c

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d3.hex_65.Thm_AvramDividend_Classical_scale_resolvent_convolution_of_scale_integrability
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_30.hex_c9.Thm_AvramDividend_Classical_unbounded_psi_two_discounts_common_tail
import Theorems.hex_14.hex_87.Thm_LoeffenRenaud2010_Bridges_continuous_on_nonnegative_volterra_convolution
import Theorems.hex_b5.hex_46.Thm_Kyprianou_Ch08_StageB_right_origin_add_vanishing_eq
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V) :
    ∀ x : ℝ, V x-W x = r*convolution W V 0 x := by
  have ht : ∃ b : ℝ, ∀ θ : ℝ, b < θ → 0 ≤ θ ∧ q < L.ψ θ ∧ q+r < L.ψ θ := by
    by_cases hBV : L.BoundedVariation
    · have hD : 0 < L.drift := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
      obtain ⟨b,hb,h⟩ := p2m81_bv_driftpos_eventual_psi_above_no_standing_public L (q+r)
        (add_pos hq hr) hD hBV
      exact ⟨b,fun θ hθ => ⟨hb.trans hθ.le,by linarith [h θ hθ.le],h θ hθ.le⟩⟩
    · obtain ⟨b,_,h⟩ := unbounded_psi_two_discounts_common_tail L hBV q (q+r) hq.le
        (add_nonneg hq.le hr.le)
      exact ⟨b,h⟩
  obtain ⟨b,hb⟩ := ht
  have hpos := scale_resolvent_convolution_of_scale_integrability L q (q+r) b W V hW hV hb
    ⟨b+1,by linarith⟩
  let K (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, W (x-y) * V y
  have hK0 : K 0 = 0 := by simp [K]
  have hK : ContinuousOn K (Ici 0) :=
    LoeffenRenaud2010.Bridges.continuous_on_nonnegative_volterra_convolution W V hW.2.2.1 hV.2.2.1
  have huv (x : ℝ) (hx : 0 < x) : V x = W x + r*K x := by
    have H := hpos x hx
    rw [← intervalIntegral.integral_of_le hx.le] at H
    have E := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x)
      (fun z : ℝ => W z * V (x-z)) x
    simp only [sub_self,sub_zero] at E
    have S : (∫ y in (0:ℝ)..x, W y * V (x-y)) = K x := by
      rw [← E]
      congr 1
      funext y
      rw [sub_sub_cancel]
    simpa [S] using H
  have h0 : V 0 = W 0 := by
    have H (F : ℝ → ℝ) (hF : ContinuousOn F (Ici 0)) :
        Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
      (hF 0 (Set.mem_Ici.mpr (le_refl 0))).mono Ioi_subset_Ici_self
    exact Kyprianou.Ch08.StageB.right_origin_add_vanishing_eq V W K r
      (H V hV.2.2.1) (H W hW.2.2.1) (by simpa only [hK0] using H K hK) huv
  intro x
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · simp [Noba2018.Periodic.convolution,hx.le,hW.1 x hx,hV.1 x hx]
  · simp [Noba2018.Periodic.convolution,h0]
  · rw [Noba2018.Periodic.convolution,if_neg (not_le_of_gt hx),sub_zero,huv x hx]
    have hC : K x = ∫ y in (0:ℝ)..x, V y * W (x-y) := by
      unfold K
      congr 1
      funext y
      exact mul_comm _ _
    rw [← hC]
    ring
