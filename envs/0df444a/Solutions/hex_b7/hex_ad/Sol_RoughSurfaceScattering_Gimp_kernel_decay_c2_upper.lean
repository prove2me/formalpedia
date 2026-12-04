-- Prove2me | solution 1 for RoughSurfaceScattering.Gimp_kernel_decay_c2_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T04:50:53.193644+00:00
-- url     : https://prove2.me/submissions/70f18bac-efba-4e11-b17b-d9b1e658f357
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace KDUF

lemma cmp_rpow (r u w : ℝ) (hr : 0 ≤ r) (huw : |u - w| ≤ r) :
    (1 + |u|) ^ (-(3 / 2 : ℝ)) ≤ (1 + r) ^ (3 / 2 : ℝ) * (1 + |w|) ^ (-(3 / 2 : ℝ)) := by
  have hle : 1 + |w| ≤ (1 + r) * (1 + |u|) := by
    have : |w| ≤ |u| + |u - w| := by
      calc |w| = |u - (u - w)| := by ring_nf
        _ ≤ |u| + |u - w| := abs_sub _ _
    nlinarith [abs_nonneg u]
  have key : (1 + |w|) ^ (3 / 2 : ℝ) ≤ ((1 + r) * (1 + |u|)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at key
  have hu : 0 < (1 + |u|) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hw : 0 < (1 + |w|) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  rw [← div_eq_mul_inv, le_div_iff₀ hw]
  calc ((1 + |u|) ^ (3 / 2 : ℝ))⁻¹ * (1 + |w|) ^ (3 / 2 : ℝ)
      ≤ ((1 + |u|) ^ (3 / 2 : ℝ))⁻¹ * ((1 + r) ^ (3 / 2 : ℝ) * (1 + |u|) ^ (3 / 2 : ℝ)) := by
        gcongr
    _ = (1 + r) ^ (3 / 2 : ℝ) := by field_simp

lemma coord_le (z : R2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

lemma normalUp_norm (f : ℝ → ℝ) (s : ℝ) : ‖normalUp f s‖ = 1 := by
  have hpos : 0 < arcDen f s := Real.sqrt_pos.mpr (by positivity)
  have hpt : ‖pt (deriv f s) (-1)‖ = arcDen f s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pt, arcDen]
    ring_nf
  rw [normalUp, norm_neg, normal, norm_smul, hpt, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

end KDUF

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (haf : ∀ t, a < f t)
    (x0 : R2) (hx0 : a < x0 1) (hΓ : x0 1 ≠ f (x0 0)) :
    ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ x ∈ Metric.ball x0 r, ∀ t : ℝ,
      (‖Gimp k a 1 x (gpt f t)‖ ≤ C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x' => Gimp k a 1 x' (gpt f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' (gpt f t)) x'') x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ))) ∧
      (‖fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x' => fderiv ℝ (fun y => Gimp k a 1 x' y) (gpt f t) (normalUp f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x'' => fderiv ℝ
            (fun x' => fderiv ℝ (fun y => Gimp k a 1 x' y) (gpt f t) (normalUp f t)) x'') x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ))) := by
  have hfc : Continuous f := hf.1.continuous
  obtain ⟨Cf, hCf⟩ := hf.2.2.1
  set S : Set R2 := {z | z 1 = f (z 0)} with hSdef
  have hS : IsClosed S := isClosed_eq (by fun_prop) (hfc.comp (by fun_prop))
  have hne : S.Nonempty := ⟨gpt f 0, by simp [hSdef, gpt, pt]⟩
  have hx0S : x0 ∉ S := hΓ
  set d := Metric.infDist x0 S with hd
  have hdpos : 0 < d := (hS.notMem_iff_infDist_pos hne).1 hx0S
  set r := min (d / 2) ((x0 1 - a) / 2) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by linarith)
  have hr1 : r ≤ d / 2 := min_le_left _ _
  have hr2 : r ≤ (x0 1 - a) / 2 := min_le_right _ _
  set B := max (x0 1 + r) Cf with hB
  obtain ⟨C, hC⟩ := Gimp_offdiag_decay k hk a B (d / 2) (by positivity)
  refine ⟨r, hr, C * (1 + r) ^ (3 / 2 : ℝ), fun x hx t => ?_⟩
  have hxx0 : ‖x - x0‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  have c1 : |x 1 - x0 1| < r := by
    have := KDUF.coord_le (x - x0) 1; simp only [PiLp.sub_apply] at this; linarith
  have c0 : |x 0 - x0 0| ≤ r := by
    have := KDUF.coord_le (x - x0) 0; simp only [PiLp.sub_apply] at this; linarith
  have hxa : a < x 1 := by
    have := (abs_lt.1 c1).1; linarith
  have hxB : x 1 ≤ B := by
    have := (abs_lt.1 c1).2; exact le_trans (by linarith) (le_max_left _ _)
  have hy1 : (gpt f t) 1 = f t := by simp [gpt, pt]
  have hy0 : (gpt f t) 0 = t := by simp [gpt, pt]
  have hya : a < (gpt f t) 1 := by rw [hy1]; exact haf t
  have hyB : (gpt f t) 1 ≤ B := by
    rw [hy1]; exact le_trans (abs_le.1 (hCf t)).2 (le_max_right _ _)
  have hsep : d / 2 ≤ ‖x - gpt f t‖ := by
    have hmem : gpt f t ∈ S := by simp [hSdef, gpt, pt]
    have h1 : d ≤ dist x0 (gpt f t) := Metric.infDist_le_dist_of_mem hmem
    have h2 : dist x0 (gpt f t) ≤ ‖x0 - x‖ + ‖x - gpt f t‖ := by
      rw [dist_eq_norm]
      calc ‖x0 - gpt f t‖ = ‖(x0 - x) + (x - gpt f t)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at h2
    linarith
  have hv : ‖normalUp f t‖ ≤ 1 := (KDUF.normalUp_norm f t).le
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC x (gpt f t) hxa hxB hya hyB hsep (normalUp f t) hv
  rw [hy0] at b1 b2 b3 b4 b5 b6
  have hC0 : 0 ≤ C := by
    have hp : 0 < (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have := (norm_nonneg _).trans b1
    exact nonneg_of_mul_nonneg_left this hp
  have cmp : C * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) ≤
      C * (1 + r) ^ (3 / 2 : ℝ) * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) := by
    rw [mul_assoc]
    gcongr
    apply KDUF.cmp_rpow r _ _ hr.le
    have : x 0 - t - (x0 0 - t) = x 0 - x0 0 := by ring
    rw [this]; exact c0
  exact ⟨⟨b1.trans cmp, b2.trans cmp, b3.trans cmp⟩, ⟨b4.trans cmp, b5.trans cmp, b6.trans cmp⟩⟩
