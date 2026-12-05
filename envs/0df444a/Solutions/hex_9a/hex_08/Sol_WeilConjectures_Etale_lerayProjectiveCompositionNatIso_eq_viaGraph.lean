-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_eq_viaGraph
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:07.258613+00:00
-- url     : https://prove2.me/submissions/a9d5bc98-be31-435e-b250-33e2e3b4c4bd

import Mathlib
import Definitions.hex_80.hex_7f.Def_WeilConjectures_Etale_LerayCompositionViaModelHeavy
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_eq_viaGraph`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayProjectiveCompositionNatIso lerayCompactificationGraph)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in
private theorem viaModel_congr {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    (G : WeilConjectures.PoincareDuality.TraceFK.LerayCompactificationGraph w j p k q (i ≫ r))
    (v v' : X ⟶ pullback G.b k) (hv : v = v') [IsOpenImmersion v] [IsOpenImmersion v']
    (h₁ : v ≫ pullback.fst G.b k = G.u) (h₂ : v ≫ pullback.snd G.b k = i ≫ r)
    (h₁' : v' ≫ pullback.fst G.b k = G.u) (h₂' : v' ≫ pullback.snd G.b k = i ≫ r)
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayCompositionViaModel w j p k q i r hr G v h₁ h₂ E hE =
      lerayCompositionViaModel w j p k q i r hr G v' h₁' h₂' E hE := by
  subst hv
  rfl

/-- The Leray composition isomorphism is the composition through the chosen compactification graph -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE =
      lerayCompositionViaGraph w j p k q i r hr (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) E hE := by
  let G := lerayCompactificationGraph w j p k q (i ≫ r) hp hq h
  have hm := G.exists_open_model
  haveI : IsOpenImmersion hm.choose := hm.choose_spec.1
  have e : lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE =
      lerayCompositionViaModel w j p k q i r hr G hm.choose hm.choose_spec.2.1 hm.choose_spec.2.2 E hE := rfl
  rw [e]
  haveI := isOpenImmersion_graphLift G
  exact viaModel_congr w j p k q i r hr G _ _
    (pullback.hom_ext (by rw [hm.choose_spec.2.1, pullback.lift_fst])
      (by rw [hm.choose_spec.2.2, pullback.lift_snd])) _ _ _ _ E hE

end WeilConjectures.Etale
end

end
