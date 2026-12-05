-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Additivity.isEmpty_pullback_of_apply
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:49.582026+00:00
-- url     : https://prove2.me/submissions/44d85797-1cba-48ad-8cf8-6866520b0270

import Mathlib
import Definitions.hex_f5.hex_4b.Def_WeilConjectures_TraceFormula_AdditivityCompactProj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Additivity.isEmpty_pullback_of_apply`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

/-- A fibre product with a map landing in the removed closed set is empty -/
theorem _root_.solution {X X' Y' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)
    (σ : Y' ⟶ X') (t : L.T) (hσ : ∀ y, p (σ y) = L.iZ (L.k t)) :
    IsEmpty ↑(pullback (j' p L ≫ iZ' p L) σ) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : p ((j' p L ≫ iZ' p L) (pullback.fst (j' p L ≫ iZ' p L) σ x)) =
      p (σ (pullback.snd (j' p L ≫ iZ' p L) σ x)) := by
    rw [← Scheme.Hom.comp_apply (pullback.fst _ _) (j' p L ≫ iZ' p L), pullback.condition,
      Scheme.Hom.comp_apply]
  rw [hσ] at hx
  have hm : (j' p L ≫ iZ' p L) ≫ p = pullback.fst L.j (bcZ L p) ≫ L.j ≫ L.iZ := by
    rw [Category.assoc, iZ'_comp, ← Category.assoc, j', ← pullback.condition, Category.assoc]
  rw [← Scheme.Hom.comp_apply _ p, hm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hx
  have h1 := L.iZ.isClosedEmbedding.injective hx
  have h2 : L.j (pullback.fst L.j (bcZ L p) (pullback.fst (j' p L ≫ iZ' p L) σ x)) ∈
      (openCompl L.k : Set L.Z) := by
    rw [← Scheme.Opens.range_ι (openCompl L.k)]
    exact ⟨_, rfl⟩
  exact h2 ⟨t, h1.symm⟩

end WeilConjectures.TraceFormula.Additivity
end

end
