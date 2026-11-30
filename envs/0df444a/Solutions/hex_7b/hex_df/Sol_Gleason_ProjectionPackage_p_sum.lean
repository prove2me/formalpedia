-- Prove2me | solution 1 for Gleason.ProjectionPackage.p_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:18.75558+00:00
-- url     : https://prove2.me/submissions/ab633e3a-ff36-4b22-a380-cb72877d5980

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_b9.hex_52.Thm_Gleason_ProjectionPackage_p_zero
public import Theorems.hex_bf.hex_e1.Thm_Gleason_ProjectionPackage_isStarProjection_sum
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {ι : Type*} (P : ι → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : ∀ i j, i ≠ j → P i * P j = 0) (s : Finset ι) :
    OP.p (∑ i ∈ s, P i) = ∑ i ∈ s, OP.p (P i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [OP.p_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine OP.additive _ _ (hP a) (isStarProjection_sum P hP horth s) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => horth a j (fun h => ha (h ▸ hj))
end Gleason.ProjectionPackage
