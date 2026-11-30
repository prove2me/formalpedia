-- Prove2me | solution 1 for diskGreen_L2_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:17.673819+00:00
-- url     : https://prove2.me/submissions/d82c14fc-e708-4fb2-929a-5072bd9e61b4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_4a.hex_77.Thm_continuous_diskGreenTr
public import Theorems.hex_7f.hex_56.Thm_integral_ball_log_sq_small
public import Theorems.hex_6e.hex_90.Thm_integral_sq_diskGreen_sub_tr_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w - w₀‖ < δ →
      ∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreen w₀ η) ^ 2 ≤ ε := by
  obtain ⟨t, ht0, ht1, htε⟩ := integral_ball_log_sq_small
    (show 0 < ε * π ^ 2 / 12 by positivity)
  set V := volume.real (ball (0 : ℂ) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real, Complex.volume_ball]; simp [pi_pos]
  set s := √(ε / (6 * V))
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have huc := (isCompact_closedBall (0 : ℂ) 1 |>.prod (isCompact_closedBall (0 : ℂ) 1))
    |>.uniformContinuousOn_of_continuous (continuous_diskGreenTr ht0).continuousOn
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc s hs
  refine ⟨δ, hδ, fun w hw hww => ?_⟩
  obtain ⟨i1, b1⟩ := integral_sq_diskGreen_sub_tr_le ht0 ht1 hw
  obtain ⟨i2, b2⟩ := integral_sq_diskGreen_sub_tr_le ht0 ht1 hw₀
  have hunif : ∀ η ∈ closedBall (0 : ℂ) 1, |diskGreenTr t w η - diskGreenTr t w₀ η| ≤ s := by
    intro η hη
    have := hδu (w, η) ⟨mem_closedBall_zero_iff.2 hw, hη⟩ (w₀, η)
      ⟨mem_closedBall_zero_iff.2 hw₀, hη⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]; exact hww)
    exact (Real.dist_eq _ _ ▸ this).le
  have hmid : IntegrableOn (fun η => (diskGreenTr t w η - diskGreenTr t w₀ η) ^ 2) (ball 0 1) := by
    refine Integrable.of_bound ?_ (s ^ 2) ?_
    · exact (((continuous_diskGreenTr ht0).comp (Continuous.prodMk_right w)).sub
        ((continuous_diskGreenTr ht0).comp (Continuous.prodMk_right w₀))).pow 2
        |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hunif η (ball_subset_closedBall hη)) 2
  have hpt : ∀ η, (diskGreen w η - diskGreen w₀ η) ^ 2 ≤
      3 * (diskGreen w η - diskGreenTr t w η) ^ 2 +
      3 * (diskGreenTr t w η - diskGreenTr t w₀ η) ^ 2 +
      3 * (diskGreen w₀ η - diskGreenTr t w₀ η) ^ 2 := by
    intro η
    nlinarith [sq_nonneg (diskGreen w η - diskGreenTr t w η - (diskGreenTr t w η - diskGreenTr t w₀ η)),
      sq_nonneg (diskGreen w η - diskGreenTr t w η + (diskGreen w₀ η - diskGreenTr t w₀ η)),
      sq_nonneg (diskGreenTr t w η - diskGreenTr t w₀ η + (diskGreen w₀ η - diskGreenTr t w₀ η))]
  have hsum : IntegrableOn (fun η => 3 * (diskGreen w η - diskGreenTr t w η) ^ 2 +
      3 * (diskGreenTr t w η - diskGreenTr t w₀ η) ^ 2 +
      3 * (diskGreen w₀ η - diskGreenTr t w₀ η) ^ 2) (ball 0 1) :=
    ((i1.const_mul 3).add (hmid.const_mul 3)).add (i2.const_mul 3)
  have hlhs : IntegrableOn (fun η => (diskGreen w η - diskGreen w₀ η) ^ 2) (ball 0 1) := by
    refine Integrable.mono' hsum ?_ (Eventually.of_forall fun η => ?_)
    · exact ((measurable_diskGreen_left w).sub (measurable_diskGreen_left w₀)).pow_const 2
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt η
  have hmidb : ∫ η in ball (0 : ℂ) 1, (diskGreenTr t w η - diskGreenTr t w₀ η) ^ 2 ≤ s ^ 2 * V := by
    have := setIntegral_mono_on hmid (integrableOn_const (measure_ball_lt_top.ne) (C := s ^ 2))
      measurableSet_ball fun η hη => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hunif η (ball_subset_closedBall hη)) 2
    simpa [V, mul_comm] using this
  have hsV : s ^ 2 * V = ε / 6 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  calc ∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreen w₀ η) ^ 2
      ≤ ∫ η in ball (0 : ℂ) 1, (3 * (diskGreen w η - diskGreenTr t w η) ^ 2 +
          3 * (diskGreenTr t w η - diskGreenTr t w₀ η) ^ 2 +
          3 * (diskGreen w₀ η - diskGreenTr t w₀ η) ^ 2) :=
        setIntegral_mono_on hlhs hsum measurableSet_ball fun η _ => hpt η
    _ = 3 * (∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreenTr t w η) ^ 2) +
          3 * (∫ η in ball (0 : ℂ) 1, (diskGreenTr t w η - diskGreenTr t w₀ η) ^ 2) +
          3 * (∫ η in ball (0 : ℂ) 1, (diskGreen w₀ η - diskGreenTr t w₀ η) ^ 2) := by
        rw [integral_add (f := fun η => 3 * (diskGreen w η - diskGreenTr t w η) ^ 2 +
          3 * (diskGreenTr t w η - diskGreenTr t w₀ η) ^ 2)
          ((i1.const_mul 3).add (hmid.const_mul 3)) (i2.const_mul 3),
          integral_add (f := fun η => 3 * (diskGreen w η - diskGreenTr t w η) ^ 2)
          (i1.const_mul 3) (hmid.const_mul 3), integral_const_mul,
          integral_const_mul, integral_const_mul]
    _ ≤ 3 * ((ε * π ^ 2 / 12) / π ^ 2) + 3 * (ε / 6) + 3 * ((ε * π ^ 2 / 12) / π ^ 2) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left
            (b1.trans (div_le_div_of_nonneg_right htε (by positivity))) (by norm_num)
        · rw [← hsV]; exact mul_le_mul_of_nonneg_left hmidb (by norm_num)
        · exact mul_le_mul_of_nonneg_left
            (b2.trans (div_le_div_of_nonneg_right htε (by positivity))) (by norm_num)
    _ = ε := by field_simp; ring
