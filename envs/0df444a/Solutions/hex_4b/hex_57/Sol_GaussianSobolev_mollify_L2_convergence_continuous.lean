-- Prove2me | solution 1 for GaussianSobolev.mollify_L2_convergence_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:41.650028+00:00
-- url     : https://prove2.me/submissions/00903200-75c1-4fe9-8e2b-2bc198edc8a1

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_f4.hex_82.Thm_GaussianSobolev_mollify_tendsto_uniformly_on_compact
import Theorems.hex_70.hex_80.Thm_GaussianSobolev_stdMollifierPi_tsupport_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 400000
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hK : IsCompact (Metric.closedBall (0 : E n) (2 * R + 1)) := isCompact_closedBall 0 (2 * R + 1)
  have hμ : volume (Metric.closedBall (0 : E n) (2 * R + 1)) < ⊤ := by
    exact measure_closedBall_lt_top
  have h_unif := mollify_tendsto_uniformly_on_compact hK hg_cont
  rw [Metric.tendstoUniformlyOn_iff] at h_unif
  have hμ_toReal : (volume (Metric.closedBall (0 : E n) (2 * R + 1))).toReal ≥ 0 :=
    ENNReal.toReal_nonneg
  set μK := (volume (Metric.closedBall (0 : E n) (2 * R + 1))).toReal with hμK_def
  have h_denom_pos : 0 < 2 * Real.sqrt μK + 1 := by linarith [Real.sqrt_nonneg μK]
  by_cases hδ_top : δ = ⊤
  · simp only [hδ_top, le_top, Filter.eventually_iff_exists_mem]
    exact ⟨Set.univ, Filter.univ_mem, fun _ _ => trivial⟩
  set η := δ.toReal / (2 * Real.sqrt μK + 1) with hη_def
  have hη_pos : 0 < η := by
    apply div_pos
    · exact ENNReal.toReal_pos hδ.ne' hδ_top
    · exact h_denom_pos
  have h_evt := h_unif η hη_pos
  have h_evt_sqrt : ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), ε * Real.sqrt (n : ℝ) < 1 := by
    by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_lt_one, Filter.eventually_true]
    · have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have h_bound : 0 < 1 / Real.sqrt (n : ℝ) := div_pos one_pos hn_pos
      filter_upwards [Ioo_mem_nhdsGT h_bound] with ε hε
      calc ε * Real.sqrt n < (1 / Real.sqrt n) * Real.sqrt n := by
            apply mul_lt_mul_of_pos_right hε.2 hn_pos
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hn_pos)
  have h_evt_pos : ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Set.Ioi 0), 0 < ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hε
  filter_upwards [h_evt, h_evt_sqrt, h_evt_pos] with ε hε_unif hε_sqrt hε_pos
  have h_supp_diff : ∀ x, x ∉ Metric.closedBall (0 : E n) (2 * R + 1) → (mollify ε g - g) x = 0 := by
    intro x hx
    simp only [Pi.sub_apply]
    have hg_x : g x = 0 := by
      by_contra hg_ne
      have hx_supp : x ∈ tsupport g := subset_closure (Function.mem_support.mpr hg_ne)
      have hx_ball : x ∈ Metric.closedBall 0 (2 * R) := hg_supp hx_supp
      have h_subset : Metric.closedBall (0 : E n) (2 * R) ⊆ Metric.closedBall 0 (2 * R + 1) := by
        apply Metric.closedBall_subset_closedBall
        linarith
      exact hx (h_subset hx_ball)
    rw [hg_x]
    simp only [mollify, sub_zero]
    apply integral_eq_zero_of_ae
    filter_upwards with (y : E n)
    by_cases hy : stdMollifierPi n ε y = 0
    · simp only [hy, mul_zero, Pi.zero_apply]
    · have hy_supp : y ∈ tsupport (stdMollifierPi n ε) :=
        subset_closure (Function.mem_support.mpr hy)
      have hy_norm : ‖y‖ ≤ ε * Real.sqrt (n : ℝ) := by
        have h := stdMollifierPi_tsupport_subset hε_pos hy_supp
        rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hxy : x - y ∉ Metric.closedBall (0 : E n) (2 * R) := by
        simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        intro hxy_in
        have h_tri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
        linarith
      have hg_xy : g (x - y) = 0 := by
        by_contra h_ne
        exact hxy (hg_supp (subset_closure (Function.mem_support.mpr h_ne)))
      simp only [hg_xy, zero_mul, Pi.zero_apply]
  have h_pointwise_bound : ∀ x ∈ Metric.closedBall (0 : E n) (2 * R + 1),
      dist (mollify ε g x) (g x) < η := fun x hx => by rw [dist_comm]; exact hε_unif x hx
  have h_restrict : eLpNorm (mollify ε g - g) 2 volume =
      eLpNorm (mollify ε g - g) 2 (volume.restrict (Metric.closedBall 0 (2 * R + 1))) := by
    symm
    apply eLpNorm_restrict_eq_of_support_subset
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not_in
    exact hx (h_supp_diff x hx_not_in)
  rw [h_restrict]
  calc eLpNorm (mollify ε g - g) 2 (volume.restrict (Metric.closedBall 0 (2 * R + 1)))
      ≤ eLpNorm (fun (_ : E n) => η) 2 (volume.restrict (Metric.closedBall 0 (2 * R + 1))) := by
        apply eLpNorm_mono_ae
        rw [Filter.eventually_iff_exists_mem]
        use Set.univ
        constructor
        · exact Filter.univ_mem
        · intro x _
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη_pos]
          simp only [Pi.sub_apply]
          by_cases hx_in : x ∈ Metric.closedBall (0 : E n) (2 * R + 1)
          · specialize h_pointwise_bound x hx_in
            rw [dist_eq_norm, Real.norm_eq_abs] at h_pointwise_bound
            exact le_of_lt h_pointwise_bound
          · have h := h_supp_diff x hx_in
            simp only [Pi.sub_apply] at h
            rw [h, abs_zero]
            exact hη_pos.le
    _ = ENNReal.ofReal |η| * (volume.restrict (Metric.closedBall (0 : E n) (2 * R + 1)) Set.univ) ^ (1/2 : ℝ) := by
        rw [eLpNorm_const]
        · congr 1
          · rw [Real.enorm_eq_ofReal_abs]
        · norm_num
        · intro h
          rw [Measure.restrict_eq_zero] at h
          have hvol : volume (Metric.closedBall (0 : E n) (2 * R + 1)) = 0 := h
          have h_rad_pos : (0 : ℝ) < 2 * R + 1 := by linarith
          by_cases hn : n = 0
          · subst hn
            haveI : IsEmpty (Fin 0) := inferInstance
            haveI : Subsingleton (E 0) := inferInstance
            have h_univ : Metric.closedBall (0 : E 0) (2 * R + 1) = Set.univ := by
              ext x; simp [Metric.mem_closedBall, Subsingleton.elim x 0, dist_self, h_rad_pos.le]
            rw [h_univ] at hvol
            have h_ne : (volume : Measure (E 0)) ≠ 0 := NeZero.ne volume
            exact (MeasureTheory.Measure.measure_univ_ne_zero.mpr h_ne) hvol
          · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
            rw [EuclideanSpace.volume_closedBall] at hvol
            simp only [mul_eq_zero] at hvol
            rcases hvol with h_pow | h_const
            · have : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * R + 1) ^ Fintype.card (Fin n) := by
                apply ENNReal.pow_pos
                exact ENNReal.ofReal_pos.mpr h_rad_pos
              rw [h_pow] at this
              exact (lt_irrefl 0 this).elim
            · have hgamma : 0 < Real.Gamma (Fintype.card (Fin n) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
              have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
              have hpow : 0 < Real.sqrt Real.pi ^ Fintype.card (Fin n) := pow_pos hsqrt _
              have h_pos : 0 < Real.sqrt Real.pi ^ Fintype.card (Fin n) / Real.Gamma (Fintype.card (Fin n) / 2 + 1) :=
                div_pos hpow hgamma
              have h_ne : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt Real.pi ^ Fintype.card (Fin n) / Real.Gamma (Fintype.card (Fin n) / 2 + 1)) :=
                ENNReal.ofReal_pos.mpr h_pos
              rw [h_const] at h_ne
              exact (lt_irrefl 0 h_ne).elim
    _ = ENNReal.ofReal η * (volume (Metric.closedBall (0 : E n) (2 * R + 1))) ^ (1/2 : ℝ) := by
        rw [abs_of_pos hη_pos, Measure.restrict_apply_univ]
    _ ≤ δ := by
        rw [hη_def]
        by_cases hμK_zero : μK = 0
        · have h_vol_zero : (volume (Metric.closedBall (0 : E n) (2 * R + 1))) = 0 := by
            simp only [hμK_def, ENNReal.toReal_eq_zero_iff] at hμK_zero
            cases hμK_zero with
            | inl h => exact h
            | inr h => exact absurd h hμ.ne
          rw [h_vol_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
          simp only [mul_zero, zero_le]
        · have hμK_pos : 0 < μK := lt_of_le_of_ne hμ_toReal (Ne.symm hμK_zero)
          have h_sqrt_pos : 0 < Real.sqrt μK := Real.sqrt_pos.mpr hμK_pos
          have h1 : (volume (Metric.closedBall (0 : E n) (2 * R + 1))) ^ (1/2 : ℝ) =
              ENNReal.ofReal (Real.sqrt μK) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hμ.ne]
            rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
            congr 1
            rw [Real.sqrt_eq_rpow, hμK_def]
          rw [h1, ← ENNReal.ofReal_mul (le_of_lt hη_pos)]
          calc ENNReal.ofReal ((δ.toReal / (2 * Real.sqrt μK + 1)) * Real.sqrt μK)
              = ENNReal.ofReal (δ.toReal * Real.sqrt μK / (2 * Real.sqrt μK + 1)) := by ring_nf
            _ ≤ ENNReal.ofReal (δ.toReal * (2 * Real.sqrt μK + 1) / (2 * Real.sqrt μK + 1)) := by
                apply ENNReal.ofReal_le_ofReal
                apply div_le_div_of_nonneg_right _ (le_of_lt h_denom_pos)
                apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
                linarith [h_sqrt_pos]
            _ = ENNReal.ofReal δ.toReal := by
                congr 1
                rw [mul_div_assoc, div_self (ne_of_gt h_denom_pos), mul_one]
            _ ≤ δ := ENNReal.ofReal_toReal_le
end GaussianSobolev
