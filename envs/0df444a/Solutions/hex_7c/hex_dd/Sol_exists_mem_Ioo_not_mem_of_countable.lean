-- Prove2me | solution 1 for exists_mem_Ioo_not_mem_of_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:18.673192+00:00
-- url     : https://prove2.me/submissions/c5c21f99-bb96-4f00-9488-a84f52001e34

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
theorem _root_.solution {S : Set ℝ} (hS : S.Countable) {x y : ℝ}
    (hxy : x < y) : ∃ t ∈ Ioo x y, t ∉ S := by
  obtain ⟨t, ht, htI⟩ := (hS.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hxy)
  exact ⟨t, htI, ht⟩
