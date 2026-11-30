-- Prove2me | solution 1 for Annulus.volume_strip_inter_ball_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:16.224368+00:00
-- url     : https://prove2.me/submissions/bf093df6-dd94-431c-b3b9-10d7a053d6d3

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_1b.hex_f3.Thm_Annulus_J_neg
public import Theorems.hex_7b.hex_4d.Thm_Annulus_J_J
public import Theorems.hex_8e.hex_5a.Thm_Annulus_volume_eq_frame_preimage

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {n : Plane} (hn : ‖n‖ = 1) (m t : ℝ) (c : Plane) (R : ℝ) :
    volume ({x : Plane | |inner ℝ x n - m| ≤ t} ∩ closedBall c R) ≤
      ENNReal.ofReal (4 * R * t) := by
  set e : Plane := -J n with he_def
  have he : ‖e‖ = 1 := by rw [he_def, norm_neg, norm_J, hn]
  have hJe : J e = n := by rw [he_def, J_neg, J_J, neg_neg]
  rw [volume_eq_frame_preimage 0 e he]
  have hsub : frame 0 e ⁻¹' ({x : Plane | |inner ℝ x n - m| ≤ t} ∩ closedBall c R) ⊆
      Icc (inner ℝ c e - R) (inner ℝ c e + R) ×ˢ Icc (m - t) (m + t) := by
    intro p hp
    simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, mem_closedBall] at hp
    obtain ⟨h1, h2⟩ := hp
    have hin : frameInv 0 e (frame 0 e p) = p := frameInv_frame he p
    have hp1 : inner ℝ (frame 0 e p) e = p.1 := by
      have := congrArg Prod.fst hin; simpa [frameInv] using this
    have hp2 : inner ℝ (frame 0 e p) n = p.2 := by
      have := congrArg Prod.snd hin; simpa [frameInv, hJe] using this
    rw [hp2] at h1
    have h3 : |inner ℝ (frame 0 e p - c) e| ≤ R := by
      calc |inner ℝ (frame 0 e p - c) e| ≤ ‖frame 0 e p - c‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ R := by rw [he, mul_one, ← dist_eq_norm]; exact h2
    rw [inner_sub_left, hp1] at h3
    simp only [mem_prod, mem_Icc]
    constructor
    · constructor <;> linarith [abs_le.1 h3]
    · constructor <;> linarith [abs_le.1 h1]
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rcases lt_or_ge t 0 with ht | ht
  · rw [ENNReal.ofReal_of_nonpos (p := m + t - (m - t)) (by linarith), mul_zero]
    exact zero_le
  rcases lt_or_ge R 0 with hR | hR
  · rw [ENNReal.ofReal_of_nonpos (p := inner ℝ c e + R - (inner ℝ c e - R)) (by linarith),
      zero_mul]
    exact zero_le
  rw [← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal; nlinarith
end Annulus
