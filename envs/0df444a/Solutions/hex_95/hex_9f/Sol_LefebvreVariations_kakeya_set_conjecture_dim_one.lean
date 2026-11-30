-- Prove2me | solution 1 for LefebvreVariations.kakeya_set_conjecture_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T14:20:32.525623+00:00
-- url     : https://prove2.me/submissions/8a01d8e5-dce3-4e34-99e0-83fd01af3d59

import Mathlib
import Definitions.hex_ee.hex_5b.Def_FCP_Kakeya

set_option autoImplicit false

open FCP.Kakeya

theorem solution : KakeyaSetConjectureDim 1 := by
  intro S hS
  set v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with hvdef
  have hv : ‖v‖ = 1 := by simp [hvdef]
  obtain ⟨a, ha⟩ := hS v hv
  have hiso : Isometry (fun t : ℝ => a + t • v) := by
    refine Isometry.of_dist_eq fun s t => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h : a + s • v - (a + t • v) = (s - t) • v := by
      rw [sub_smul]
      abel
    rw [h, norm_smul, hv, mul_one]
  have himg : affineSegment ℝ a (a + v) = (fun t : ℝ => a + t • v) '' Set.Icc (0 : ℝ) 1 := by
    unfold affineSegment
    congr 1
    ext t
    simp [AffineMap.lineMap_apply, add_comm]
  have hint : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : dimH (affineSegment ℝ a (a + v)) = 1 := by
    rw [himg, hiso.dimH_image, Real.dimH_of_nonempty_interior hint]
    simp
  apply le_antisymm
  · calc dimH S ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := dimH_mono (Set.subset_univ _)
      _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := Real.dimH_univ_eq_finrank _
      _ = ((1 : ℕ) : ENNReal) := by simp
  · have h2 : dimH (affineSegment ℝ a (a + v)) ≤ dimH S := dimH_mono ha
    rw [h1] at h2
    simpa using h2

