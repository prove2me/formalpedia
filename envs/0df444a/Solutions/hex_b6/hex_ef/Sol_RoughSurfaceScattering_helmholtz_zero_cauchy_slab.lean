-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_zero_cauchy_slab
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T23:00:22.212671+00:00
-- url     : https://prove2.me/submissions/83a0fbc9-93b3-4e9f-91a9-0d598c8fd977
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_9a.hex_39.Thm_RoughSurfaceScattering_helmholtz_cauchy_local_zero
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ∀ x ∈ {x : R2 | c < x 1 ∧ x 1 < d}, v x = 0 := by
  obtain ⟨V, hVo, hVne, hVS, hV0⟩ := helmholtz_cauchy_local_zero k hk c d hcd v hv hH h0 h1
  set S : Set R2 := {x | c < x 1 ∧ x 1 < d}
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  have hSo : IsOpen S := (isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)
  have hSconv : Convex ℝ S := by
    have hlin : IsLinearMap ℝ fun x : R2 => x 1 :=
      ⟨fun x y => by simp, fun r x => by simp⟩
    exact (convex_halfSpace_gt hlin c).inter (convex_halfSpace_lt hlin d)
  have hSne : S.Nonempty := ⟨pt 0 ((c + d) / 2), by simp [S, pt]; constructor <;> linarith⟩
  have hSc : IsConnected S := hSconv.isConnected hSne
  have hz : IsHelmholtzOn S k (fun _ => (0 : ℂ)) := by
    intro x _
    simp
  intro x hx
  exact helmholtz_unique_continuation k S hSo hSc v (fun _ => 0) hv contDiffOn_const hH hz
    V hVo hVne hVS hV0 x hx
