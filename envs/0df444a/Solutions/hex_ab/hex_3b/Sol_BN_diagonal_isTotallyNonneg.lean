-- Prove2me | solution 1 for BN.diagonal_isTotallyNonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:02:02.460305+00:00
-- url     : https://prove2.me/submissions/e5d7fa06-96b9-4c58-907d-a6babc3d0e7f

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    IsTotallyNonneg (diagonal d) := by
  intro k I J hI hJ
  by_cases hIJ : I = J
  · subst hIJ
    have hdiag : (diagonal d).submatrix I I = diagonal (d ∘ I) := by
      ext i j
      simp only [submatrix_apply, diagonal]
      by_cases hij : i = j
      · simp [hij]
      · have : I i ≠ I j := hI.injective.ne hij
        simp [hij, this]
    rw [hdiag, det_diagonal]
    exact prod_nonneg fun i _ => hd _
  · have himg : univ.image I ≠ univ.image J := by
      intro h
      have hc : (univ.image I).card = k := by
        rw [card_image_of_injective _ hI.injective, card_univ, Fintype.card_fin]
      have hIunq := orderEmbOfFin_unique hc
        (fun i => mem_image_of_mem _ (mem_univ _)) hI
      have hJunq := orderEmbOfFin_unique (h ▸ hc)
        (fun i => show J i ∈ univ.image I from h ▸ mem_image_of_mem _ (mem_univ _)) hJ
      exact hIJ (hIunq.trans hJunq.symm)
    have hss : ¬ univ.image I ⊆ univ.image J ∨ ¬ univ.image J ⊆ univ.image I :=
      not_and_or.mp fun h => himg (Subset.antisymm h.1 h.2)
    rcases hss with hsub | hsub
    · obtain ⟨x, hxI, hxJ⟩ := not_subset.mp hsub
      obtain ⟨i, _, rfl⟩ := mem_image.mp hxI
      refine (det_eq_zero_of_row_eq_zero i ?_).symm.le
      intro j
      have : I i ≠ J j := by
        intro h
        exact hxJ (mem_image.mpr ⟨j, mem_univ _, h.symm⟩)
      simp [submatrix_apply, diagonal, this]
    · obtain ⟨x, hxJ, hxI⟩ := not_subset.mp hsub
      obtain ⟨j, _, rfl⟩ := mem_image.mp hxJ
      refine (det_eq_zero_of_column_eq_zero j ?_).symm.le
      intro i
      have : I i ≠ J j := by
        intro h
        exact hxI (mem_image.mpr ⟨i, mem_univ _, h⟩)
      simp [submatrix_apply, diagonal, this]
end BN
