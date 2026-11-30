-- Prove2me | solution 1 for Auto.aux_prismCoordinates_kernelArguments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:11:00.19656+00:00
-- url     : https://prove2.me/submissions/1a304d3b-bd8d-44b3-b62a-6749b6df284d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply
public import Theorems.hex_f3.hex_0e.Thm_Auto_aux_coordinateSum_prismFiber
public import Theorems.hex_b3.hex_15.Thm_Auto_aux_prismCoordinates_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n)
    (u : RealVector k) (s : ℝ) (z : RealVector n) :
    ((aux_prismCoordinates n k hkn (u, (s, z))).1.2 -
        (aux_prismCoordinates n k hkn (u, (s, z))).1.1,
      coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).1.1 +
        coordinateSum (aux_prismCoordinates n k hkn (u, (s, z))).2) = (u, s) := by
  let e := aux_concatVectorEquiv n k hkn
  obtain ⟨p, rfl⟩ := e.surjective z
  rcases p with ⟨a, t⟩
  have hcoords : aux_prismCoordinates n k hkn (u, (s, e (a, t))) =
      ((a, a + u), aux_prismFiber s a t) := by
    change aux_prismCoordinates n k hkn
      (u, (s, (aux_concatVectorEquiv n k hkn) (a, t))) =
        ((a, a + u), aux_prismFiber s a t)
    rw [aux_concatVectorEquiv_apply]
    exact aux_prismCoordinates_apply n k hkn u a s t
  rw [hcoords]
  apply Prod.ext
  · funext j
    change a j + u j - a j = u j
    ring
  · rw [aux_coordinateSum_prismFiber]
    ring
end Auto
