-- Prove2me | solution 1 for WeilConjectures.Etale.finiteStrata_of_closeds
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:04.902981+00:00
-- url     : https://prove2.me/submissions/fc0587b2-90db-4b06-9cc1-4bb9ec6fdfb3

import Mathlib
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Theorems.hex_93.hex_e5.Thm_WeilConjectures_Etale_exists_finite_stratum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteStrata_of_closeds`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {U X : Scheme.{u}} (j : U ⟶ X)

variable [Etale j] [IsSeparated j] [QuasiCompact j]

/-- Every closed subset admits finite strata for an étale separated quasi-compact morphism -/
theorem _root_.solution [IsNoetherian X] (Z : TopologicalSpace.Closeds X) :
    FiniteStrata j (Z : Set X) := by
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
  by_cases hZ : (Z : Set X).Nonempty
  · obtain ⟨T, t, ht, hfin, hne, hsub, hcl⟩ := exists_finite_stratum j Z hZ
    let Z' : TopologicalSpace.Closeds X := ⟨(Z : Set X) \ Set.range t, hcl⟩
    have hlt : Z' < Z := by
      refine lt_of_le_of_ne (fun y hy ↦ hy.1) ?_
      intro h
      obtain ⟨y, hy⟩ := hne
      have hyZ : y ∈ (Z' : Set X) := by rw [h]; exact hsub hy
      exact hyZ.2 hy
    obtain ⟨ι, hι, T', t', hi, hf, hd, hu⟩ := ih Z' hlt
    let T'' : Option ι → Scheme.{u} := fun o ↦ Option.rec T T' o
    let t'' : ∀ o, T'' o ⟶ X := fun o ↦ Option.rec (motive := fun o ↦ T'' o ⟶ X) t t' o
    have hsub' : ∀ k, Set.range (t' k) ⊆ (Z : Set X) \ Set.range t := by
      intro k
      have : Set.range (t' k) ⊆ ⋃ k, Set.range (t' k) :=
        Set.subset_iUnion (fun k ↦ Set.range (t' k)) k
      rw [hu] at this
      exact this
    refine ⟨Option ι, inferInstance, T'', t'', ?_, ?_, ?_, ?_⟩
    · rintro (_ | k)
      · exact ht
      · exact hi k
    · rintro (_ | k)
      · exact hfin
      · exact hf k
    · rintro (_ | k) (_ | l) hkl
      · exact absurd rfl hkl
      · exact Set.disjoint_left.2 fun y hy hy' ↦ (hsub' l hy').2 hy
      · exact Set.disjoint_left.2 fun y hy hy' ↦ (hsub' k hy).2 hy'
      · exact hd (fun h ↦ hkl (by rw [h]))
    · ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨(_ | k), hy⟩
        · exact hsub hy
        · exact (hsub' k hy).1
      · intro hy
        by_cases hyt : y ∈ Set.range t
        · exact ⟨none, hyt⟩
        · have : y ∈ ⋃ k, Set.range (t' k) := by rw [hu]; exact ⟨hy, hyt⟩
          obtain ⟨k, hk⟩ := Set.mem_iUnion.1 this
          exact ⟨some k, hk⟩
  · refine ⟨PEmpty, inferInstance, PEmpty.elim, fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i,
      fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty] at hZ
    rw [hZ]
    exact Set.iUnion_of_empty _

end WeilConjectures.Etale
end

end
