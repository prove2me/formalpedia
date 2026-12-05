-- Prove2me | solution 1 for WeilConjectures.TraceFormula.NoetherProj.exists_cover_of_dimLT
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T04:56:37.073135+00:00
-- url     : https://prove2.me/submissions/ff7fa585-51c2-422c-a3f8-b76c7d534d91

import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Definitions.hex_7e.hex_21.Def_WeilConjectures_TraceFormula_ChainDimensionBoundComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.NoetherProj.exists_cover_of_dimLT`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TopologicalSpace Order

namespace WeilConjectures.TraceFormula.NoetherProj

variable {X : Type*} [TopologicalSpace X]

/-- A closed set of dimension less than m is covered by m opens of a family meeting every finite set -/
theorem _root_.solution [NoetherianSpace X] {ι : Type*} (U : ι → Set X)
    (hU : ∀ t, IsOpen (U t)) (hfin : ∀ P : Set X, P.Finite → ∃ t, P ⊆ U t) :
    ∀ (m : ℕ) (Z : Set X), IsClosed Z → DimLT Z m → ∃ ts : Fin m → ι, Z ⊆ ⋃ k, U (ts k) := by
  intro m
  induction m with
  | zero =>
    intro Z hZ hd
    refine ⟨Fin.elim0, ?_⟩
    rw [eq_empty_of_dimLT_zero hZ hd]
    exact Set.empty_subset _
  | succ m ih =>
    intro Z hZ hd
    obtain ⟨P, hPf, hP⟩ := exists_points_dimLT hZ
    obtain ⟨t, ht⟩ := hfin P hPf
    have hd' := hP (U t)ᶜ (fun y hy h ↦ h (ht hy)) m hd
    obtain ⟨ts, hts⟩ := ih (Z ∩ (U t)ᶜ) (hZ.inter (hU t).isClosed_compl) hd'
    refine ⟨Fin.cons t ts, fun z hz ↦ ?_⟩
    by_cases hzt : z ∈ U t
    · exact Set.mem_iUnion.2 ⟨0, by simpa using hzt⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hts ⟨hz, hzt⟩)
      exact Set.mem_iUnion.2 ⟨k.succ, by simpa using hk⟩

end WeilConjectures.TraceFormula.NoetherProj

end
