-- Prove2me | solution 1 for stdSimplexCoordMap_comp_freeCoordSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:08.883843+00:00
-- url     : https://prove2.me/submissions/83b3699b-1adc-43ce-b438-1c7007d3feea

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
theorem _root_.solution (i j : ι) (hij : i ≠ j) :
    (fun u : ι → R => u ∘ Equiv.swap i j) ∘ stdSimplexCoordMap i =
      stdSimplexCoordMap i ∘ stdSimplexFreeCoordSwap i j hij := by
  funext x q
  by_cases hqi : q = i
  · subst q
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    rw [stdSimplexCoordMap_apply_of_ne i j (Ne.symm hij), stdSimplexCoordMap_apply_self,
      sum_stdSimplexFreeCoordSwap]
    ring
  · by_cases hqj : q = j
    · subst q
      simp only [Function.comp_apply, Equiv.swap_apply_right, stdSimplexCoordMap_apply_self]
      rw [stdSimplexCoordMap_apply_of_ne i j (Ne.symm hij),
        stdSimplexFreeCoordSwap_apply_ji]
    · rw [Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hqi hqj,
        stdSimplexCoordMap_apply_of_ne i q hqi]
      change x ⟨q, hqi⟩ =
        stdSimplexCoordMap i (stdSimplexFreeCoordSwap i j hij x) q
      rw [stdSimplexCoordMap_apply_of_ne i q hqi]
      symm
      apply stdSimplexFreeCoordSwap_apply_of_ne
      intro h
      exact hqj (congrArg Subtype.val h)
