-- Prove2me | solution 1 for Annulus.radius_le_one_of_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:37.139859+00:00
-- url     : https://prove2.me/submissions/f6eaafac-7fb9-46f8-b023-5a130d5e408a

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution {c : Plane} {s : ℝ} (h : ball c s ⊆ unitDisk) : s ≤ 1 := by
  by_contra hs
  push_neg at hs
  set v : Plane := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  set t := (1 + s) / 2
  have ht1 : 1 < t := by simp only [t]; linarith
  have hts : t < s := by simp only [t]; linarith
  have hin : ∀ y, ‖y - c‖ < s → ‖y‖ ≤ 1 := fun y hy => by
    have := h (show y ∈ ball c s by rwa [mem_ball, dist_eq_norm])
    simpa [unitDisk] using this
  have h1 := hin (c + t • v) (by simp [norm_smul, hv, abs_of_pos (by linarith : (0:ℝ) < t), hts])
  have h2 := hin (c - t • v) (by simp [norm_smul, hv, abs_of_pos (by linarith : (0:ℝ) < t), hts])
  have h3 : ‖(c + t • v) - (c - t • v)‖ ≤ ‖c + t • v‖ + ‖c - t • v‖ := norm_sub_le _ _
  have h4 : ‖(c + t • v) - (c - t • v)‖ = 2 * t := by
    rw [show (c + t • v) - (c - t • v) = (2 * t) • v by rw [mul_smul]; module]
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith
end Annulus
