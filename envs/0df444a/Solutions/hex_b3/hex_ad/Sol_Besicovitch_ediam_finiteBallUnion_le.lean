-- Prove2me | solution 1 for Besicovitch.ediam_finiteBallUnion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:43.955375+00:00
-- url     : https://prove2.me/submissions/d17c552a-ba86-46f0-8e5d-0703e53ec646

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion
public import Theorems.hex_2d.hex_58.Thm_Besicovitch_mem_finiteBallUnion
attribute [local simp] Besicovitch.mem_finiteBallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset ι} (hsupport : support.Nonempty)
    (center : support → X) (radius : support → ℝ) :
    Metric.ediam (finiteBallUnion support center radius) ≤
      ENNReal.ofReal (support.attach.sup' hsupport.attach fun i ↦
        support.attach.sup' hsupport.attach fun j ↦
          dist (center i) (center j) + radius i + radius j) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  obtain ⟨i, hi⟩ := mem_finiteBallUnion.mp hx
  obtain ⟨j, hj⟩ := mem_finiteBallUnion.mp hy
  calc
    dist x y ≤ dist x (center i) + dist (center i) (center j) + dist (center j) y :=
      dist_triangle4 _ _ _ _
    _ ≤ radius i + dist (center i) (center j) + radius j := by
      exact add_le_add (add_le_add hi.le le_rfl) (Metric.mem_ball'.mp hj).le
    _ = dist (center i) (center j) + radius i + radius j := by ring
    _ ≤ support.attach.sup' hsupport.attach (fun i ↦
        support.attach.sup' hsupport.attach fun j ↦
          dist (center i) (center j) + radius i + radius j) := by
      calc
        _ ≤ support.attach.sup' hsupport.attach (fun j ↦
            dist (center i) (center j) + radius i + radius j) :=
          Finset.le_sup' _ (Finset.mem_attach _ j)
        _ ≤ _ := Finset.le_sup'
          (fun i ↦ support.attach.sup' hsupport.attach fun j ↦
            dist (center i) (center j) + radius i + radius j)
          (Finset.mem_attach _ i)
end Besicovitch
