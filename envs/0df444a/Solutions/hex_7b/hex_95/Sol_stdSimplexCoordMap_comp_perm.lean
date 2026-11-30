-- Prove2me | solution 1 for stdSimplexCoordMap_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:03.440658+00:00
-- url     : https://prove2.me/submissions/3ea2c353-8a79-46df-aff0-3347463c59af

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
variable [CommRing R]
theorem _root_.solution (i : ι) (σ : Equiv.Perm ι)
    (x : {j : ι // j ≠ σ i} → R) :
  stdSimplexCoordMap (σ i) x ∘ σ =
    stdSimplexCoordMap i (fun ⟨j, hj⟩ ↦
      x ⟨σ j, fun h ↦ hj (σ.injective h)⟩) := by
  have hu : stdSimplexCoordMap (σ i) x ∘ σ ∈ stdSimplexAffineSet := by
    change stdSimplexCoordMap (σ i) x ∘ σ ∈ fintypeAffineCoords ι R
    rw [mem_fintypeAffineCoords_iff_sum]
    have hsum : ∑ q, stdSimplexCoordMap (σ i) x q = 1 :=
      sum_stdSimplexCoordMap (σ i) x
    rw [← hsum]
    exact Equiv.sum_comp σ (stdSimplexCoordMap (σ i) x)
  symm
  rw [← stdSimplexCoordMap_coordProj i hu]
  congr 1
  funext ⟨j, hj⟩
  change x ⟨σ j, _⟩ = stdSimplexCoordMap (σ i) x (σ j)
  rw [stdSimplexCoordMap_apply_of_ne (σ i) (σ j) (fun h => hj (σ.injective h))]
