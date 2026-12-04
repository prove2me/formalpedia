-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_cauchy_local_zero
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T02:25:04.983476+00:00
-- url     : https://prove2.me/submissions/1037aebb-533c-44e7-a5f4-386b870f7e05
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_65.hex_b3.Thm_RoughSurfaceScattering_helmholtz_zero_extension_analytic

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ∃ V : Set R2, IsOpen V ∧ V.Nonempty ∧ V ⊆ {x | c < x 1 ∧ x 1 < d} ∧ ∀ x ∈ V, v x = 0 := by
  have hA := helmholtz_zero_extension_analytic k hk c d hcd v hv hH h0 h1
  set w : R2 → ℂ := fun x => if c < x 1 then v x else 0 with hw
  have hc1 : Continuous (fun x : R2 => x 1) := by fun_prop
  have hU : IsPreconnected {x : R2 | x 1 < d} := by
    refine (Convex.isPreconnected ?_)
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · have e1 := mul_lt_mul_of_pos_left hx ha'
      have e2 := mul_le_mul_of_nonneg_left hy.le hb
      have e3 : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
      linarith
  have hz0 : pt 0 (c - 1) ∈ {x : R2 | x 1 < d} := by simp [pt]; linarith
  have hev : w =ᶠ[𝓝 (pt 0 (c - 1))] 0 := by
    have : (pt 0 (c - 1)) 1 < c := by simp [pt]
    filter_upwards [hc1.continuousAt.eventually (gt_mem_nhds this)] with x hx
    simp [hw, not_lt.2 hx.le]
  have hEq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz0 hev
  refine ⟨{x | c < x 1 ∧ x 1 < d}, (isOpen_lt continuous_const hc1).inter
    (isOpen_lt hc1 continuous_const), ⟨pt 0 ((c + d) / 2), by simp [pt]; constructor <;> linarith⟩,
    subset_rfl, fun x hx => ?_⟩
  have := hEq hx.2
  simpa [hw, hx.1] using this
