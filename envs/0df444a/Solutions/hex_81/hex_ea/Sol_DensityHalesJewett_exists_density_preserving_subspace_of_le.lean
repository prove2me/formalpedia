-- Prove2me | solution 1 for DensityHalesJewett.exists_density_preserving_subspace_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:20.560212+00:00
-- url     : https://prove2.me/submissions/7688e56f-ec7c-42c8-b596-7fcea39945e1

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
public import Theorems.hex_ee.hex_3c.Thm_DensityHalesJewett_exists_dense_prefixCoordinateWord
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      (A.dens : ℝ) ≤ (Subspace.relativeDensity V A : ℝ) := by
  obtain ⟨y, hy⟩ := exists_dense_prefixCoordinateWord hmn A
  refine ⟨prefixCoordinateSubspace hmn y, ?_⟩
  simpa only [Subspace.relativeDensity, prefixCoordinateSubspace_apply] using hy
end DensityHalesJewett
