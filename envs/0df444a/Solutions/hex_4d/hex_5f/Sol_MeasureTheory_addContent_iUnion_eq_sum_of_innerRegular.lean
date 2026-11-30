-- Prove2me | solution 1 for MeasureTheory.addContent_iUnion_eq_sum_of_innerRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:10:16.045213+00:00
-- url     : https://prove2.me/submissions/dc2725bc-f7b1-4b10-b388-6ae193b5f4b9

import Definitions.hex_ae.hex_2a.Def_SourceProof_6aebf038c4865bf4438737fd
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.Topology.Compactness.CompactSystem

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/

/-!
# σ-additivity of inner regular contents

An additive content on a ring of sets which is inner regular with respect to a compact system
contained in the ring is σ-additive.

## Main statements

* `tendsto_zero_of_innerRegular_addContent`: such a content is continuous at `∅`.
* `addContent_iUnion_eq_sum_of_innerRegular`: such a content is σ-additive, if it takes finite
  values.
-/

public section

open Filter Set

open scoped ENNReal Topology

open MeasureTheory

variable {α : Type*} {C R : Set (Set α)} {s : ℕ → Set α}


theorem solution (hR : IsSetRing R) (m : AddContent ℝ≥0∞ R)
    (hm_ne_top : ∀ s ∈ R, m s ≠ ∞)
    (hC : IsCompactSystem C) (hCR : C ⊆ R)
    (h_reg : ∀ A ∈ R, ∀ ε, 0 < ε → ∃ K ∈ C, K ⊆ A ∧ m (A \ K) ≤ ε)
    ⦃f : ℕ → Set α⦄ (hf : ∀ i, f i ∈ R) (hUf : (⋃ i, f i) ∈ R)
    (h_disj : Pairwise (Function.onFun Disjoint f)) :
    m (⋃ i, f i) = ∑' i, m (f i) := by
  first
  | exact Prove2MeSourceProof.h_6aebf038c4865bf4438737fd
  | apply Prove2MeSourceProof.h_6aebf038c4865bf4438737fd <;> assumption
