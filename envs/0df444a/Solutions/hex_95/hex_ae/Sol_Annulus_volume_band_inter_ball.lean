-- Prove2me | solution 1 for Annulus.volume_band_inter_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:14.007351+00:00
-- url     : https://prove2.me/submissions/e1d5e6fa-8d9a-4cd5-811b-079e8387e05f

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Theorems.hex_7b.hex_4d.Thm_Annulus_J_J
public import Theorems.hex_1b.hex_f3.Thm_Annulus_J_neg
public import Theorems.hex_ae.hex_c8.Thm_Annulus_frame_inner_Je
public import Theorems.hex_b5.hex_c0.Thm_Annulus_le_volume_of_frame_rect
public import Theorems.hex_31.hex_a2.Thm_Annulus_norm_frame_sub_sq


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution {w s : ℝ} (hw0 : 0 < w) (hs : 2 * w ≤ s) {z ν : Plane}
    (hν : ‖ν‖ = 1) {o : ℝ} {S : Set Plane}
    (hband : ∀ x : Plane, o ≤ inner ℝ x ν → inner ℝ x ν ≤ o + w / 2 → x ∈ S)
    (hzo : |inner ℝ z ν - o| ≤ s) :
    ENNReal.ofReal (3 / 2 * w * s) ≤ volume (S ∩ ball z (2 * s)) := by
  set e : Plane := -J ν
  have he : ‖e‖ = 1 := by simp only [e, norm_neg, norm_J, hν]
  have hJe : J e = ν := by simp only [e, J_neg, J_J, neg_neg]
  have h := le_volume_of_frame_rect (c := z) he (S := S ∩ ball z (2 * s))
    (a := -(3 / 2 * s)) (b := 3 / 2 * s) (a' := o - inner ℝ z ν)
    (b' := o - inner ℝ z ν + w / 2) (by linarith) (fun p hp1 hp2 => by
      have hin := frame_inner_Je (c := z) he p
      rw [hJe, inner_sub_left] at hin
      refine ⟨hband _ (by linarith [hp2.1]) (by linarith [hp2.2]), ?_⟩
      rw [mem_ball, dist_eq_norm]
      have hn := norm_frame_sub_sq (c := z) he p
      have h1 : p.1 ^ 2 ≤ (3 / 2 * s) ^ 2 := by
        rw [← sq_abs]; gcongr; rw [abs_le]; exact ⟨hp1.1, hp1.2⟩
      have h2 : p.2 ^ 2 ≤ (5 / 4 * s) ^ 2 := by
        rw [← sq_abs]; gcongr
        rw [abs_le] at hzo ⊢
        constructor <;> linarith [hp2.1, hp2.2, hzo.1, hzo.2]
      have hs0 : 0 < s := by linarith
      have : ‖frame z e p - z‖ ^ 2 < (2 * s) ^ 2 := by nlinarith
      exact (sq_lt_sq₀ (norm_nonneg _) (by linarith)).mp this)
  refine le_trans (le_of_eq ?_) h
  congr 1; ring
end Annulus
