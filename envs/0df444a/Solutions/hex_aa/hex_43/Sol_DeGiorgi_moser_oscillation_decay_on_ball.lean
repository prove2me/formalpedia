-- Prove2me | solution 1 for DeGiorgi.moser_oscillation_decay_on_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:02:46.107169+00:00
-- url     : https://prove2.me/submissions/9944f53a-8df4-42f3-893b-dd5d279c83fb

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_6b.hex_b7.Thm_DeGiorgi_moserDecayAlpha_pos
import Theorems.hex_4d.hex_70.Thm_DeGiorgi_moserDecayAlpha_le_one
import Theorems.hex_7f.hex_74.Thm_DeGiorgi_closedBall_subset_unitBall_of_mem_closedBall_half
import Theorems.hex_41.hex_9e.Thm_DeGiorgi_ae_upper_of_ae_abs_le
import Theorems.hex_b3.hex_4d.Thm_DeGiorgi_ae_lower_of_ae_abs_le
import Theorems.hex_85.hex_de.Thm_DeGiorgi_ae_neg_upper_of_ae_lower
import Theorems.hex_07.hex_d7.Thm_DeGiorgi_ae_neg_lower_of_ae_upper
import Theorems.hex_9d.hex_68.Thm_DeGiorgi_essSup_sub_const_add_ballMeasure
import Theorems.hex_1b.hex_6e.Thm_DeGiorgi_essInf_sub_const_add_ballMeasure
import Theorems.hex_1f.hex_86.Thm_DeGiorgi_essSup_const_sub_add_ballMeasure
import Theorems.hex_dd.hex_82.Thm_DeGiorgi_essInf_const_sub_add_ballMeasure
import Theorems.hex_0e.hex_18.Thm_DeGiorgi_oscillation_decay_from_shifted_harnack
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_dc.hex_19.Thm_DeGiorgi_IsSolution_neg_ball
import Theorems.hex_5d.hex_3a.Thm_DeGiorgi_IsSolution_restrict_ball
import Theorems.hex_f7.hex_15.Thm_DeGiorgi_IsSolution_sub_const_ball
import Theorems.hex_4a.hex_b4.Thm_DeGiorgi_IsSubsolution_neg_ball
import Theorems.hex_77.hex_f6.Thm_DeGiorgi_IsSubsolution_restrict_ball
import Theorems.hex_4a.hex_b9.Thm_DeGiorgi_IsSubsolution_sub_const_ball
import Theorems.hex_3b.hex_24.Thm_DeGiorgi_IsSupersolution_neg_ball
import Theorems.hex_71.hex_cb.Thm_DeGiorgi_IsSupersolution_restrict_ball
import Theorems.hex_1b.hex_0a.Thm_DeGiorgi_IsSupersolution_sub_const_ball
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_f9.hex_e1.Thm_DeGiorgi_harnack_on_ball_ae_pos
import Theorems.hex_8e.hex_c3.Thm_DeGiorgi_le_of_forall_pos_add_bound
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_be.hex_19.Thm_DeGiorgi_restrict_ball_ne_zero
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
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsol : IsSolution A.1 u)
    {c : E} (hc : c ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrq : r ≤ (1 / 4 : ℝ))
    (K : ℝ)
    (hu_bound : ∀ᵐ z ∂ ballMeasure c r, |u z| ≤ K) :
    essSup u (ballMeasure c (r / 2 : ℝ)) - essInf u (ballMeasure c (r / 2 : ℝ)) ≤
      (1 - moserDecayAlpha A) *
        (essSup u (ballMeasure c r) - essInf u (ballMeasure c r)) := by
  have hc_closed : c ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ) := by
    exact Metric.mem_closedBall.2 (le_of_lt (by simpa using hc))
  have hsub_closed : Metric.closedBall c r ⊆ Metric.ball (0 : E) 1 :=
    closedBall_subset_unitBall_of_mem_closedBall_half (d := d) hc_closed hr.le hrq
  have hsub_ball : Metric.ball c r ⊆ Metric.ball (0 : E) 1 :=
    Metric.ball_subset_closedBall.trans hsub_closed
  let Ar : NormalizedEllipticCoeff d (Metric.ball c r) :=
    NormalizedEllipticCoeff.restrict A hsub_ball
  have hsol_r : IsSolution Ar.1 u := by
    change IsSolution ((A.1).restrict hsub_ball) u
    exact hsol.restrict_ball (d := d) Metric.isOpen_ball hr hsub_closed
  set α : ℝ := moserDecayAlpha A
  set M : ℝ := essSup u (ballMeasure c r)
  set m : ℝ := essInf u (ballMeasure c r)
  set S : ℝ := essSup u (ballMeasure c (r / 2 : ℝ))
  set i : ℝ := essInf u (ballMeasure c (r / 2 : ℝ))
  have hα_pos : 0 < α := by
    simpa [α] using moserDecayAlpha_pos (d := d) A
  have hα_nonneg : 0 ≤ α := hα_pos.le
  have hα_le : α ≤ 1 := by
    simpa [α] using moserDecayAlpha_le_one (d := d) hd A
  have hαH :
      α * Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) = 1 := by
    dsimp [α, moserDecayAlpha]
    rw [← Real.exp_add]
    have hsum :
        -(C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) +
            (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) = 0 := by
      ring
    rw [hsum, Real.exp_zero]
  refine le_of_forall_pos_add_bound ?_
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hhalf_subset : Metric.ball c (r / 2 : ℝ) ⊆ Metric.ball c r := by
    exact Metric.ball_subset_ball (by nlinarith [hr])
  have hu_upper : ∀ᵐ z ∂ ballMeasure c r, u z ≤ K :=
    ae_upper_of_ae_abs_le hu_bound
  have hu_lower : ∀ᵐ z ∂ ballMeasure c r, -K ≤ u z :=
    ae_lower_of_ae_abs_le hu_bound
  have hu_upper_half : ∀ᵐ z ∂ ballMeasure c (r / 2 : ℝ), u z ≤ K :=
    ae_restrict_of_ae_restrict_of_subset hhalf_subset hu_upper
  have hu_lower_half : ∀ᵐ z ∂ ballMeasure c (r / 2 : ℝ), -K ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset hhalf_subset hu_lower
  have hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u := ⟨-K, hu_lower⟩
  have hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u := ⟨K, hu_upper⟩
  have hu_bdd_below_half : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c (r / 2 : ℝ))) u :=
    ⟨-K, hu_lower_half⟩
  have hu_bdd_above_half : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c (r / 2 : ℝ))) u :=
    ⟨K, hu_upper_half⟩
  have hμ_half_ne : ballMeasure c (r / 2 : ℝ) ≠ 0 := by
    exact restrict_ball_ne_zero (c := c) (r := (r / 2 : ℝ)) (by nlinarith [hr])
  have hneg_upper_half : ∀ᵐ z ∂ ballMeasure c (r / 2 : ℝ), -u z ≤ K :=
    ae_neg_upper_of_ae_lower hu_lower_half
  have hneg_lower_half : ∀ᵐ z ∂ ballMeasure c (r / 2 : ℝ), -K ≤ -u z :=
    ae_neg_lower_of_ae_upper hu_upper_half
  have hneg_bdd_above_half :
      Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c (r / 2 : ℝ))) (fun z => -u z) :=
    ⟨K, hneg_upper_half⟩
  have hneg_bdd_below_half :
      Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c (r / 2 : ℝ))) (fun z => -u z) :=
    ⟨-K, hneg_lower_half⟩
  have hm_ae : ∀ᵐ z ∂ ballMeasure c r, m ≤ u z := by
    simpa [m] using (ae_essInf_le (μ := ballMeasure c r) (f := u) (hf := hu_bdd_below))
  have hM_ae : ∀ᵐ z ∂ ballMeasure c r, u z ≤ M := by
    simpa [M] using (ae_le_essSup (μ := ballMeasure c r) (f := u) (hf := hu_bdd_above))
  have hsol_lo : IsSolution Ar.1 (fun z => u z - m + δ) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, δ] using
      (hsol_r.sub_const_ball (d := d) hr (m - δ))
  have hsol_hi : IsSolution Ar.1 (fun z => M - u z + δ) := by
    have hneg : IsSolution Ar.1 (fun z => -u z) := hsol_r.neg_ball (d := d) hr
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, δ] using
      (hneg.sub_const_ball (d := d) hr (-M - δ))
  have hpos_lo : ∀ᵐ z ∂ ballMeasure c r, 0 < u z - m + δ := by
    filter_upwards [hm_ae] with z hz
    linarith
  have hpos_hi : ∀ᵐ z ∂ ballMeasure c r, 0 < M - u z + δ := by
    filter_upwards [hM_ae] with z hz
    linarith
  have hlo_raw :=
    harnack_on_ball_ae_pos (d := d) hd (x₀ := c) (R := r) hr Ar
      (u := fun z => u z - m + δ) hpos_lo hsol_lo
  have hhi_raw :=
    harnack_on_ball_ae_pos (d := d) hd (x₀ := c) (R := r) hr Ar
      (u := fun z => M - u z + δ) hpos_hi hsol_hi
  have hsup_lo :
      essSup (fun z => u z - m + δ) (ballMeasure c (r / 2 : ℝ)) = S - m + δ := by
    simpa [S] using
      (essSup_sub_const_add_ballMeasure
        (u := u) (c := c) (r := (r / 2 : ℝ)) (m := m) (δ := δ)
        hμ_half_ne hu_bdd_below_half hu_bdd_above_half)
  have hinf_lo :
      essInf (fun z => u z - m + δ) (ballMeasure c (r / 2 : ℝ)) = i - m + δ := by
    simpa [i] using
      (essInf_sub_const_add_ballMeasure
        (u := u) (c := c) (r := (r / 2 : ℝ)) (m := m) (δ := δ)
        hμ_half_ne hu_bdd_below_half hu_bdd_above_half)
  have hsup_hi :
      essSup (fun z => M - u z + δ) (ballMeasure c (r / 2 : ℝ)) = M - i + δ := by
    simpa [i] using
      (essSup_const_sub_add_ballMeasure
        (u := u) (c := c) (r := (r / 2 : ℝ)) (M := M) (δ := δ)
        hμ_half_ne hu_bdd_below_half hu_bdd_above_half
        hneg_bdd_below_half hneg_bdd_above_half)
  have hinf_hi :
      essInf (fun z => M - u z + δ) (ballMeasure c (r / 2 : ℝ)) = M - S + δ := by
    simpa [S] using
      (essInf_const_sub_add_ballMeasure
        (u := u) (c := c) (r := (r / 2 : ℝ)) (M := M) (δ := δ)
        hμ_half_ne hu_bdd_below_half hu_bdd_above_half
        hneg_bdd_below_half hneg_bdd_above_half)
  have hlo :
      S - m + δ ≤
        Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) * (i - m + δ) := by
    rw [hsup_lo, hinf_lo] at hlo_raw
    exact hlo_raw
  have hhi :
      M - i + δ ≤
        Real.exp (C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)) * (M - S + δ) := by
    rw [hsup_hi, hinf_hi] at hhi_raw
    exact hhi_raw
  have hlo' : α * (S - m + δ) ≤ i - m + δ := by
    have hmul := mul_le_mul_of_nonneg_left hlo hα_nonneg
    rw [← mul_assoc, hαH, one_mul] at hmul
    exact hmul
  have hhi' : α * (M - i + δ) ≤ M - S + δ := by
    have hmul := mul_le_mul_of_nonneg_left hhi hα_nonneg
    rw [← mul_assoc, hαH, one_mul] at hmul
    exact hmul
  have hSi_nonneg : 0 ≤ S - i := by
    by_contra hneg
    have hlt : S < i := by
      linarith
    let a : ℝ := (S + i) / 2
    have hS_lt_a : S < a := by
      dsimp [a]
      linarith
    have ha_lt_i : a < i := by
      dsimp [a]
      linarith
    have hu_lt_a : ∀ᵐ z ∂ ballMeasure c (r / 2 : ℝ), u z < a := by
      filter_upwards [ae_le_essSup (μ := ballMeasure c (r / 2 : ℝ)) (f := u)
          (hf := hu_bdd_above_half)] with z hz
      linarith
    have ha_lt_u : ∀ᵐ z ∂ ballMeasure c (r / 2 : ℝ), a < u z := by
      filter_upwards [ae_essInf_le (μ := ballMeasure c (r / 2 : ℝ)) (f := u)
          (hf := hu_bdd_below_half)] with z hz
      linarith
    have hfalse : ∀ᵐ z ∂ ballMeasure c (r / 2 : ℝ), False := by
      filter_upwards [hu_lt_a, ha_lt_u] with z hz1 hz2
      linarith
    rw [ae_iff] at hfalse
    have hzero : (ballMeasure c (r / 2 : ℝ)) Set.univ = 0 := by
      simpa using hfalse
    exact hμ_half_ne (Measure.measure_univ_eq_zero.mp hzero)
  have hosc :
      S - i ≤ (1 - α) * (M - m) + ε := by
    have hδ_eq : 2 * δ = ε := by
      dsimp [δ]
      ring
    have hoscδ :
        S - i ≤ (1 - α) * (M - m) + 2 * δ :=
      oscillation_decay_from_shifted_harnack hα_nonneg hα_le hδ_pos.le hSi_nonneg hlo' hhi'
    simpa [hδ_eq] using hoscδ
  simpa [S, i, M, m, α] using hosc
end DeGiorgi
