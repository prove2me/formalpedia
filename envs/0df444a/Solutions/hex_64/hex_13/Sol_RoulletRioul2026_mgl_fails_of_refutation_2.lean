-- Prove2me | solution 2 for RoulletRioul2026.mgl_fails_of_refutation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:40:48.351802+00:00
-- url     : https://prove2.me/submissions/b96b324d-ccb0-4990-a9b4-dc5ea93364a2

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
namespace RoulletRioul2026

open Real Set Filter Topology

theorem _root_.solution
    (H : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ Ioo (log 3 - η₀) (log 3),
      StrictConcaveOn ℝ (Ioo (log 3 - η₀) (log 3)) (fun x => minOutEnt (ZMod 3) x y)) :
    ¬ MGLHolds (ZMod 3) := by
  intro hM
  obtain ⟨η, hη, hH⟩ := H
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcard : ((Fintype.card (ZMod 3) : ℕ) : ℝ) = 3 := by simp [ZMod.card]
  have hm1 := le_max_left (Real.log 3 - η) 0
  have hm2 := le_max_right (Real.log 3 - η) 0
  have ha1 : max (Real.log 3 - η) 0 < Real.log 3 := max_lt (by linarith) hl3
  set a := max (Real.log 3 - η) 0 with ha
  set y := (a + Real.log 3) / 2 with hy
  set x1 := (a + y) / 2 with hx1
  have hy1 : a < y := by rw [hy]; linarith
  have hy2 : y < Real.log 3 := by rw [hy]; linarith
  have hx1a : a < x1 := by rw [hx1]; linarith
  have hx1b : x1 < y := by rw [hx1]; linarith
  have hconc := hH y ⟨by linarith, hy2⟩
  have hconv := hM y ⟨by linarith, by rw [hcard]; exact hy2.le⟩
  have h1 := hconc.2 (show x1 ∈ Ioo (Real.log 3 - η) (Real.log 3) from ⟨by linarith, by linarith⟩)
    (show y ∈ Ioo (Real.log 3 - η) (Real.log 3) from ⟨by linarith, hy2⟩) (ne_of_lt hx1b)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h2 := hconv.2 (show x1 ∈ Icc (0:ℝ) (Real.log (Fintype.card (ZMod 3))) from ⟨by linarith, by rw [hcard]; linarith⟩)
    (show y ∈ Icc (0:ℝ) (Real.log (Fintype.card (ZMod 3))) from ⟨by linarith, by rw [hcard]; linarith⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  linarith

end RoulletRioul2026

