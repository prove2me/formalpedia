-- Prove2me | solution 1 for Arxivcond_mat_0107384.regular_polygon_radius
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T13:34:15.486326+00:00
-- url     : https://prove2.me/submissions/b79e8b72-6cd4-472f-82f1-6f996e75099f

import Mathlib
import Definitions.hex_13.hex_19.Def_Arxivcond_mat_0107384_Basic
import Theorems.hex_86.hex_e5.Thm_Arxivcond_mat_0107384_regularPolygon_volume
import Theorems.hex_e9.hex_12.Thm_Arxivcond_mat_0107384_closedBall_inradius_subset_regularPolygon
open MeasureTheory Filter Topology
open Arxivcond_mat_0107384

lemma polygon_subset_ball (c : Plane) (θ : ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    regularPolygon n c r θ ⊆ Metric.closedBall c r := by
  apply convexHull_min _ (convex_closedBall c r)
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, polygonVertex, add_sub_cancel_left, norm_smul,
    EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, abs_of_nonneg hr]

lemma trig_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < (n : ℝ) * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < Real.pi / n := by positivity
  have hle : Real.pi / n ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'
  have hs : 0 < Real.sin (Real.pi / n) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

lemma lim_trig : Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (Real.pi / n) * Real.cos (Real.pi / n))
    atTop (𝓝 Real.pi) := by
  have h0 : Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.pi * (Real.sinc (Real.pi / n) * Real.cos (Real.pi / n))) atTop
      (𝓝 (Real.pi * (Real.sinc 0 * Real.cos 0))) :=
    tendsto_const_nhds.mul (((Real.continuous_sinc.tendsto 0).comp h0).mul
      ((Real.continuous_cos.tendsto 0).comp h0))
  simp only [Real.sinc_zero, Real.cos_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero (by positivity)]
  field_simp

lemma lim_radius (q : ℝ) : Tendsto (fun n : ℕ => polygonRadius n q) atTop (𝓝 (diskRadius q)) := by
  unfold polygonRadius diskRadius
  exact ((tendsto_const_nhds.div lim_trig Real.pi_ne_zero).sqrt)

/-- homothety bound: points of `closedBall c b` are within `|b - R|` of `closedBall c R`. -/
lemma near_ball (c x : Plane) (b R : ℝ) (hb : 0 ≤ b) (hR : 0 ≤ R) (hx : dist x c ≤ b) :
    ∃ y ∈ Metric.closedBall c R, dist x y ≤ |b - R| := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst hb0
    have : x = c := dist_le_zero.mp hx
    exact ⟨c, Metric.mem_closedBall_self hR, by simp [this, abs_nonneg]⟩
  refine ⟨c + (R / b) • (x - c), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← dist_eq_norm]
    calc R / b * dist x c ≤ R / b * b := by gcongr
      _ = R := by field_simp
  · have : x - (c + (R / b) • (x - c)) = (1 - R / b) • (x - c) := by
      rw [sub_smul, one_smul]; abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    calc |1 - R / b| * dist x c ≤ |1 - R / b| * b := by gcongr
      _ = |b - R| := by
        rw [← abs_of_pos hbpos, ← abs_mul, abs_of_pos hbpos]; congr 1; field_simp

lemma hausdorff_bound (S : Set Plane) (c : Plane) (a b R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (h1 : Metric.closedBall c a ⊆ S) (h2 : S ⊆ Metric.closedBall c b) :
    Metric.hausdorffEDist S (Metric.closedBall c R) ≤ ENNReal.ofReal (|b - R| + |R - a|) := by
  apply Metric.hausdorffEDist_le_of_mem_edist
  · intro x hx
    obtain ⟨y, hy, hd⟩ := near_ball c x b R hb hR (h2 hx)
    refine ⟨y, hy, ?_⟩
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (R - a)])
  · intro x hx
    obtain ⟨y, hy, hd⟩ := near_ball c x R a hR ha hx
    refine ⟨y, h1 hy, ?_⟩
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (b - R)])

theorem solution (q : ℝ) (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) (c : Plane) (θ : ℝ) :
    (∀ n : ℕ, 3 ≤ n → ∀ r : ℝ, 0 ≤ r →
      volume (regularPolygon n c r θ) =
        ENNReal.ofReal ((n : ℝ) * r ^ 2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n))) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ r : ℝ, 0 ≤ r →
      (volume (regularPolygon n c r θ) = ENNReal.ofReal q ↔ r = polygonRadius n q)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (Real.pi / n) * Real.cos (Real.pi / n)) atTop
      (𝓝 Real.pi) ∧
    Tendsto (fun n : ℕ => polygonRadius n q) atTop (𝓝 (diskRadius q)) ∧
    Tendsto (fun n : ℕ => Metric.hausdorffEDist (regularPolygon n c (polygonRadius n q) θ)
      (Metric.closedBall c (diskRadius q))) atTop (𝓝 0) := by
  refine ⟨fun n hn r hr => regularPolygon_volume c θ n hn r hr, ?_, lim_trig, lim_radius q, ?_⟩
  · intro n hn r hr
    have hK := trig_pos n hn
    rw [regularPolygon_volume c θ n hn r hr, polygonRadius]
    have e : (n : ℝ) * r ^ 2 * Real.sin (Real.pi / n) * Real.cos (Real.pi / n) =
        r ^ 2 * ((n : ℝ) * Real.sin (Real.pi / n) * Real.cos (Real.pi / n)) := by ring
    rw [e, ENNReal.ofReal_eq_ofReal_iff (by positivity) hq0]
    constructor
    · intro h
      rw [← h, mul_div_assoc, div_self hK.ne', mul_one, Real.sqrt_sq hr]
    · intro h
      rw [h, Real.sq_sqrt (div_nonneg hq0 hK.le)]
      exact div_mul_cancel₀ q hK.ne'
  · set R := diskRadius q
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hlimR := lim_radius q
    have hcos : Tendsto (fun n : ℕ => Real.cos (Real.pi / n)) atTop (𝓝 1) := by
      have := (Real.continuous_cos.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => Real.pi / (n : ℝ)) atTop (𝓝 0))
      simpa [Function.comp_def] using this
    have hbound : Tendsto (fun n : ℕ => ENNReal.ofReal (|polygonRadius n q - R| +
        |R - polygonRadius n q * Real.cos (Real.pi / n)|)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have : Tendsto (fun n : ℕ => |polygonRadius n q - R| +
        |R - polygonRadius n q * Real.cos (Real.pi / n)|) atTop (𝓝 (|R - R| + |R - R * 1|)) :=
        ((hlimR.sub tendsto_const_nhds).abs).add ((tendsto_const_nhds.sub (hlimR.mul hcos)).abs)
      simpa using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · exact Eventually.of_forall fun _ => zero_le
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hr : 0 ≤ polygonRadius n q := Real.sqrt_nonneg _
      have hc : 0 ≤ Real.cos (Real.pi / n) := by
        have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have hle : Real.pi / n ≤ Real.pi / 3 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'
        have hp : 0 < Real.pi / n := by positivity
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact hausdorff_bound _ c _ _ R (mul_nonneg hr hc) hr hR (closedBall_inradius_subset_regularPolygon c θ n hn _ hr)
        (polygon_subset_ball c θ n _ hr)
