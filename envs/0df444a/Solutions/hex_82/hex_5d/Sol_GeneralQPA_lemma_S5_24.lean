-- Prove2me | solution 1 for GeneralQPA.lemma_S5_24
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:32:03.191388+00:00
-- url     : https://prove2.me/submissions/09509c25-b071-4af7-9e8b-783bcf0cd553

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

open GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace P2M_825d8577

lemma getD_map_mono {d : ℕ} {μ : Finset Box} (w1 w2 : μ → Fin d) (h : ∀ b, w1 b ≤ w2 b)
    (x : Box) (f : ℤ → ℤ) (hf : Monotone f) (dflt : ℤ) :
    ((lookupG w1 x).map f).getD dflt ≤ ((lookupG w2 x).map f).getD dflt := by
  unfold lookupG
  split_ifs with hx
  · simp only [Option.map_some, Option.getD_some]
    apply hf
    have := h ⟨x, hx⟩
    exact_mod_cast this
  · simp

lemma getD_mono {d : ℕ} {μ : Finset Box} (w1 w2 : μ → Fin d) (h : ∀ b, w1 b ≤ w2 b)
    (x : Box) (dflt : ℤ) :
    (lookupG w1 x).getD dflt ≤ (lookupG w2 x).getD dflt := by
  have := getD_map_mono w1 w2 h x id monotone_id dflt
  simpa using this

lemma key {d : ℕ} (Λ ν : Finset Box) (w1 w2 : Λ → Fin d) (h : ∀ b, w1 b ≤ w2 b) :
    ConstraintLE (inducedConstraint ν (restrictG Finset.sdiff_subset w1 : (Λ \ ν : Finset Box) → Fin d))
        (inducedConstraint ν (restrictG Finset.sdiff_subset w2 : (Λ \ ν : Finset Box) → Fin d)) := by
  have h' : ∀ b, (restrictG Finset.sdiff_subset w1 : (Λ \ ν : Finset Box) → Fin d) b ≤
      (restrictG Finset.sdiff_subset w2 : (Λ \ ν : Finset Box) → Fin d) b := by
    intro b
    exact h _
  intro b
  simp only [inducedConstraint]
  refine ⟨max_le_max (getD_mono _ _ h' _ _) (getD_map_mono _ _ h' _ _ (fun a b hab => by simpa using hab) _),
    min_le_min (getD_mono _ _ h' _ _) (getD_map_mono _ _ h' _ _ (fun a b hab => by simpa using hab) _)⟩

end P2M_825d8577

theorem solution {d : ℕ} (Λ ν : Finset Box) (hν : ν ⊆ Λ) (lw hw : Λ → Fin d)
    (hlw : IsLowestGWT Λ lw) (hhw : IsHighestGWT Λ hw) (w : Λ → Fin d) (hw' : IsGWT Λ w) :
    ConstraintLE (inducedConstraint ν (restrictG Finset.sdiff_subset lw : (Λ \ ν : Finset Box) → Fin d))
        (inducedConstraint ν (restrictG Finset.sdiff_subset w : (Λ \ ν : Finset Box) → Fin d)) ∧
      ConstraintLE (inducedConstraint ν (restrictG Finset.sdiff_subset w : (Λ \ ν : Finset Box) → Fin d))
        (inducedConstraint ν (restrictG Finset.sdiff_subset hw : (Λ \ ν : Finset Box) → Fin d)) :=
  ⟨P2M_825d8577.key Λ ν lw w (hlw.2 w hw'), P2M_825d8577.key Λ ν w hw (hhw.2 w hw')⟩

