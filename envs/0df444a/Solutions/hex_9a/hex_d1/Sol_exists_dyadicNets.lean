-- Prove2me | solution 1 for exists_dyadicNets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:28.325387+00:00
-- url     : https://prove2.me/submissions/68aa5723-5d82-4536-8ab4-747001616777

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Theorems.hex_c7.hex_c5.Thm_exists_finset_isENet_subset_of_totallyBounded


set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} (hs : TotallyBounded s) {D : ℝ} (hD : 0 < D) :
    Nonempty (DyadicNets s D) := by
  -- For each k, use exists_finset_isENet_subset_of_totallyBounded
  have h : ∀ k, ∃ t : Finset A, IsENet t (dyadicScale D k) s ∧ (t : Set A) ⊆ s := by
    intro k
    exact exists_finset_isENet_subset_of_totallyBounded (dyadicScale_pos hD k) hs
  -- Use choice to get the nets
  choose nets hnets using h
  exact ⟨⟨nets, fun k => (hnets k).1, fun k => (hnets k).2⟩⟩
