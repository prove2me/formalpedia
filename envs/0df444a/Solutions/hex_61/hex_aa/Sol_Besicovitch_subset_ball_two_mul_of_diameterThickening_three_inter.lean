-- Prove2me | solution 1 for Besicovitch.subset_ball_two_mul_of_diameterThickening_three_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:08.054523+00:00
-- url     : https://prove2.me/submissions/f18737aa-7353-44cf-b791-b00f2fa1b045

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_6f.hex_f7.Def_Besicovitch_Rectifiability_BadConvexLocalization
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
attribute [local simp] Besicovitch.mem_badConvexSets



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution
    {V C : Set X}
    (hV : IsBounded V) {z : X} {rho : ℝ}
    (hz : z ∉ diameterThickening 7 V) (hC : C ⊆ Metric.closedBall z rho)
    (htouch : (diameterThickening 3 V ∩ C).Nonempty) :
    V ⊆ Metric.ball z (2 * rho) := by
  obtain ⟨x, hxthickening, hxC⟩ := htouch
  rw [diameterThickening, Metric.mem_thickening_iff] at hxthickening
  obtain ⟨w₂, hw₂V, hxw₂⟩ := hxthickening
  have hxz : dist x z ≤ rho := by
    simpa [dist_comm] using hC hxC
  intro w₁ hw₁V
  rw [Metric.mem_ball]
  by_contra hw₁
  have hzw₁ : 2 * rho ≤ dist z w₁ := by simpa [dist_comm] using not_lt.mp hw₁
  have hw₂w₁ : dist w₂ w₁ ≤ Metric.diam V :=
    Metric.dist_le_diam_of_mem hV hw₂V hw₁V
  have hxw₁ : dist x w₁ < 4 * Metric.diam V := by
    calc
      dist x w₁ ≤ dist x w₂ + dist w₂ w₁ := dist_triangle _ _ _
      _ < 3 * Metric.diam V + Metric.diam V := add_lt_add_of_lt_of_le hxw₂ hw₂w₁
      _ = 4 * Metric.diam V := by ring
  have hrho_diam : rho < 4 * Metric.diam V := by
    have htriangle : dist z w₁ ≤ dist z x + dist x w₁ := dist_triangle _ _ _
    rw [dist_comm z x] at htriangle
    nlinarith
  have hzw₂ : dist z w₂ < 7 * Metric.diam V := by
    have htriangle : dist z w₂ ≤ dist z x + dist x w₂ := dist_triangle _ _ _
    rw [dist_comm z x] at htriangle
    nlinarith
  apply hz
  rw [diameterThickening, Metric.mem_thickening_iff]
  exact ⟨w₂, hw₂V, hzw₂⟩
end Besicovitch
