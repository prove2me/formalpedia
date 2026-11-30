-- Prove2me | solution 1 for Annulus.chord_subset_strip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:37.945748+00:00
-- url     : https://prove2.me/submissions/ecde4992-8976-49f1-85a7-4ee9022235ea

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Theorems.hex_c5.hex_cc.Thm_Annulus_mem_chord
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine
public import Theorems.hex_09.hex_c7.Thm_Annulus_inner_J_comm_abs


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution {P Q : Plank} {c : Plane} (hcP : c ∈ P.centerLine)
    (hcQ : c ∈ chord Q) :
    chord Q ⊆ {x | |inner ℝ x P.n - P.mid| ≤ 2 * kRho * |inner ℝ (J P.n) Q.n|} := by
  intro x hx
  rw [mem_chord] at hx hcQ
  simp only [mem_setOf_eq]
  have hxc : x - c = inner ℝ (x - c) (J Q.n) • J Q.n := by
    have := decomp_frame Q.norm_n (x - c)
    rw [inner_sub_left, hx.1, hcQ.1, sub_self, zero_smul, zero_add] at this
    exact this
  have h1 : inner ℝ x P.n - P.mid = inner ℝ (x - c) P.n := by
    rw [inner_sub_left, Plank.mem_centerLine.1 hcP]
  rw [h1, hxc, inner_smul_left, RCLike.conj_to_real, abs_mul]
  have h2 : |inner ℝ (x - c) (J Q.n)| ≤ 2 * kRho := by
    have := abs_real_inner_le_norm (x - c) (J Q.n)
    rw [norm_J, Q.norm_n, mul_one] at this
    refine this.trans ((norm_sub_le _ _).trans ?_)
    linarith [hx.2, hcQ.2]
  have h3 : |inner ℝ (J Q.n) P.n| = |inner ℝ (J P.n) Q.n| := inner_J_comm_abs _ _
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
end Annulus
