-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.fourFace_sdiff_base_two_colorable
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:06.585533+00:00
-- url     : https://prove2.me/submissions/2162fb0a-f7e6-4adb-ab22-5aacf01ccf05

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {T₁ T₂ T₃ T₄ : Finset V}
    (fc : FourFaceCase V T₁ T₂ T₃ T₄) :
    ∃ f : V → Bool, ∀ e ∈ (triEdges T₁ ∪ triEdges T₂ ∪ triEdges T₃ ∪ triEdges T₄) \ fourFaceBase fc,
      isCross f e = true := by
  cases fc with
  | case1 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    refine ⟨fun p => decide (p = v ∨ p = c ∨ p = z), fun e he => ?_⟩
    rcases Finset.mem_sdiff.mp he with ⟨hmem, hnot⟩
    rw [hT₁, hT₂, hT₃, hT₄, triEdges_triple hvc hvx hcx,
      triEdges_triple hvw hvc hwc, triEdges_triple hvw hvd hwd,
      triEdges_triple hwd hwz hdz] at hmem
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact (hnot.1 rfl).elim
    · simp [isCross_mk, hvx.symm, hcx.symm, hxz]
    · simp [isCross_mk, hvx.symm, hcx.symm, hxz]
    · simp [isCross_mk, hvw.symm, hwc, hwz]
    · exact (hnot.1 rfl).elim
    · simp [isCross_mk, hvw.symm, hwc, hwz]
    · simp [isCross_mk, hvw.symm, hwc, hwz]
    · simp [isCross_mk, hvd.symm, hcd.symm, hdz]
    · exact (hnot.2 rfl).elim
    · exact (hnot.2 rfl).elim
    · simp [isCross_mk, hvw.symm, hwc, hwz]
    · simp [isCross_mk, hvd.symm, hcd.symm, hdz]
  | case2 v w c d x hvw hvc hvd hvx hwc hwd hwx hcd hcx hdx hT₁ hT₂ hT₃ hT₄ =>
    refine ⟨fun p => decide (p = v ∨ p = c ∨ p = x), fun e he => ?_⟩
    rcases Finset.mem_sdiff.mp he with ⟨hmem, hnot⟩
    rw [hT₁, hT₂, hT₃, hT₄, triEdges_triple hvc hvx hcx,
      triEdges_triple hvw hvc hwc, triEdges_triple hvw hvd hwd,
      triEdges_triple hwd hwx hdx] at hmem
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact (hnot.1 rfl).elim
    · exact (hnot.2.1 rfl).elim
    · exact (hnot.2.2.1 rfl).elim
    · simp [isCross_mk, hvw.symm, hwc, hwx]
    · exact (hnot.1 rfl).elim
    · simp [isCross_mk, hvw.symm, hwc, hwx]
    · simp [isCross_mk, hvw.symm, hwc, hwx]
    · simp [isCross_mk, hvd.symm, hcd.symm, hdx]
    · exact (hnot.2.2.2 rfl).elim
    · exact (hnot.2.2.2 rfl).elim
    · simp [isCross_mk, hvw.symm, hwc, hwx]
    · simp [isCross_mk, hvd.symm, hcd.symm, hdx]
  | case3 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    refine ⟨fun p => decide (p = v ∨ p = c ∨ p = d), fun e he => ?_⟩
    rcases Finset.mem_sdiff.mp he with ⟨hmem, hnot⟩
    rw [hT₁, hT₂, hT₃, hT₄, triEdges_triple hvc hvx hcx,
      triEdges_triple hvw hvc hwc, triEdges_triple hvw hvd hwd,
      triEdges_triple hvd hvz hdz] at hmem
    simp only [fourFaceBase, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
    · exact (hnot.1 rfl).elim
    · simp [isCross_mk, hvx.symm, hcx.symm, hdx.symm]
    · simp [isCross_mk, hvx.symm, hcx.symm, hdx.symm]
    · simp [isCross_mk, hvw.symm, hwc, hwd]
    · exact (hnot.1 rfl).elim
    · simp [isCross_mk, hvw.symm, hwc, hwd]
    · simp [isCross_mk, hvw.symm, hwc, hwd]
    · exact (hnot.2 rfl).elim
    · simp [isCross_mk, hvw.symm, hwc, hwd]
    · exact (hnot.2 rfl).elim
    · simp [isCross_mk, hvz.symm, hcz.symm, hdz.symm]
    · simp [isCross_mk, hvz.symm, hcz.symm, hdz.symm]
