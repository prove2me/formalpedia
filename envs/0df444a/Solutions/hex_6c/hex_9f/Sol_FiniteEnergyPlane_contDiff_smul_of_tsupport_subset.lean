-- Prove2me | solution 1 for FiniteEnergyPlane.contDiff_smul_of_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:25:58.75406+00:00
-- url     : https://prove2.me/submissions/45340a37-c80a-4ca9-8216-f4fcc59c802e

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support



namespace FiniteEnergyPlane

open Topology Filter
open scoped ContDiff

theorem contDiff_smul_of_tsupport_subset_aux {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞} {W : Set E}
    (hW : IsOpen W) {χ : E → ℝ} {h : E → G} (hχ : ContDiff ℝ n χ) (hχW : tsupport χ ⊆ W)
    (hh : ContDiffOn ℝ n h W) : ContDiff ℝ n (fun x => χ x • h x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hh.contDiffAt (hW.mem_nhds (hχW hx)))
  · have hev : (fun y => χ y • h y) =ᶠ[𝓝 x] fun _ => (0 : G) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end FiniteEnergyPlane

open FiniteEnergyPlane

open Topology
open scoped ContDiff

theorem solution {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞} {W : Set E} (hW : IsOpen W)
    {χ : E → ℝ} {h : E → G} (hχ : ContDiff ℝ n χ) (hχW : tsupport χ ⊆ W)
    (hh : ContDiffOn ℝ n h W) : ContDiff ℝ n (fun x => χ x • h x) :=
  contDiff_smul_of_tsupport_subset_aux hW hχ hχW hh
