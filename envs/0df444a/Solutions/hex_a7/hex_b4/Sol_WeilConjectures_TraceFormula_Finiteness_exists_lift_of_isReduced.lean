-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:47.398319+00:00
-- url     : https://prove2.me/submissions/596d3460-e122-4747-a272-4da39fd86f6d

import Mathlib
import Theorems.hex_31.hex_b7.Thm_WeilConjectures_TraceFormula_Finiteness_le_ker_of_isReduced

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Maps from reduced schemes factor through immersions -/
theorem _root_.solution {S X Y : Scheme.{u}} (j : S ⟶ X) [IsImmersion j] (g : Y ⟶ X)
    [IsReduced Y] (hg : Set.range g ⊆ Set.range j) : ∃ l : Y ⟶ S, l ≫ j = g := by
  have hj : Set.range j ⊆ Set.range j.coborderRange.ι := by
    rintro _ ⟨s, rfl⟩
    exact ⟨j.liftCoborder s, by rw [← Scheme.Hom.comp_apply, j.liftCoborder_ι]⟩
  let g' : Y ⟶ j.coborderRange := IsOpenImmersion.lift j.coborderRange.ι g (hg.trans hj)
  have hg' : g' ≫ j.coborderRange.ι = g := IsOpenImmersion.lift_fac _ _ _
  have h2 : Set.range g' ⊆ j.liftCoborder.ker.support := by
    rintro _ ⟨y, rfl⟩
    refine j.liftCoborder.range_subset_ker_support ?_
    obtain ⟨s, hs⟩ := hg ⟨y, rfl⟩
    refine ⟨s, j.coborderRange.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, j.liftCoborder_ι, hs, ← hg', Scheme.Hom.comp_apply]
  have H := le_ker_of_isReduced _ g' h2
  refine ⟨IsClosedImmersion.lift j.liftCoborder g' H, ?_⟩
  calc IsClosedImmersion.lift j.liftCoborder g' H ≫ j =
      IsClosedImmersion.lift j.liftCoborder g' H ≫ j.liftCoborder ≫ j.coborderRange.ι := by
        rw [j.liftCoborder_ι]
    _ = g := by rw [IsClosedImmersion.lift_fac_assoc, hg']

variable {V' V : Scheme.{0}} (h : V' ⟶ V) [IsIntegralHom h] [UniversallyInjective h]
  [Surjective h]

end WeilConjectures.TraceFormula.Finiteness
end

end
