-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_changeTotal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:35.958951+00:00
-- url     : https://prove2.me/submissions/04c66c9f-d56d-4474-9195-b1b22fe8196c

import Mathlib
import Definitions.hex_f5.hex_e3.Def_WeilConjectures_Etale_ShriekHigherOHeavy
import Theorems.hex_61.hex_0a.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_changeTotal
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_changeTotal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayIndependentNatIso shriekHigherNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

theorem lerayIndependentHigher_hom_app {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type} [Category D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0)) (n : ℕ)
    (x : D) :
    (lerayIndependentHigher w j p k q hp hq h G hG n).hom.app x =
      (shriekHigherNatIso j p n).inv.app (G.obj x) ≫
        (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((lerayIndependentNatIso w j p k q hp hq h
            (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0) hG).hom.app x) ≫
        (shriekHigherNatIso k q n).hom.app (G.obj x) := by
  have e : (lerayIndependentHigher w j p k q hp hq h G hG n).hom.app x =
      (shriekHigherO j p n).inv.app (G.obj x) ≫
        (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((lerayIndependentO w j p k q hp hq h
            (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0) hG).hom.app x) ≫
        (shriekHigherO k q n).hom.app (G.obj x) := rfl
  rw [e, shriekHigherO_def, shriekHigherO_def, lerayIndependentO_def]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Changing the model of the composite in the Leray corner -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P P' Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (j' : X ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S) [IsProper p']
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (p' ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hp' : LocallyProjective K p') (hq : LocallyProjective K q)
    (hr : LocallyProjective K r) (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (h' : j' ≫ p' = ((i ≫ r) ≫ k) ≫ q)
    (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type} [Category D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) :
    lerayShriekCorner w j' p' k q i r hp' hq hr h' d e ℓ hd hS G hG ht =
      lerayIndependentHigher w j' p' j p hp' hp (h'.trans h.symm) G hG (2 * (d + e)) ≪≫
        lerayShriekCorner w j p k q i r hp hq hr h d e ℓ hd hS G hG ht := by
  have transport : ∀ {N m : ℤ} (hNm : N = m) {A B : DerivedCategory.Plus (SmallEtaleAbelianSheaf S)} (f : A ⟶ B),
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj A) hNm) ≫ (Hp _ m).map f =
        (Hp _ N).map f ≫ eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj B) hNm) := by
    intro N m hNm A B f
    subst hNm
    simp
  ext x
  rw [Iso.trans_hom, NatTrans.comp_app, lerayShriekCorner_app, lerayShriekCorner_app,
    lerayIndependentHigher_hom_app, lerayProjectiveEdgeNatIso_app, lerayProjectiveEdgeNatIso_app,
    lerayProjectiveCompositionNatIso_changeTotal w j p j' p' k q i r hp hp' hq hr h h']
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  rw [← reassoc_of% (transport (by push_cast; ring) _)]

end WeilConjectures.Etale
end

end
