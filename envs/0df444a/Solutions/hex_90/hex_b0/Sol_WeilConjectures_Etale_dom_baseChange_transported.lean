-- Prove2me | solution 1 for WeilConjectures.Etale.dom_baseChange_transported
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:52.235985+00:00
-- url     : https://prove2.me/submissions/5cdfb4be-4ba7-43f2-8fd3-880cd011bfe5

import Mathlib
import Theorems.hex_5a.hex_64.Thm_WeilConjectures_Etale_lerayDominatedNatIso_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dom_baseChange_transported`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P Q S X' P' Q' S' : Scheme.{0}}
  (w : S ⟶ Spec (.of K))
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (p : P ⟶ S)
  [IsProper p]
  (k : X ⟶ Q)
  [IsOpenImmersion k]
  (q : Q ⟶ S)
  [IsProper q]
  [LocallyOfFiniteType (p ≫ w)]
  [LocallyOfFiniteType (q ≫ w)]
  [TopologicalSpace.NoetherianSpace X]
  (w' : S' ⟶ Spec (.of K))
  (j' : X' ⟶ P')
  [IsOpenImmersion j']
  (p' : P' ⟶ S')
  [IsProper p']
  (k' : X' ⟶ Q')
  [IsOpenImmersion k']
  (q' : Q' ⟶ S')
  [IsProper q']
  [LocallyOfFiniteType (p' ≫ w')]
  [LocallyOfFiniteType (q' ≫ w')]
  [TopologicalSpace.NoetherianSpace X']
  {vX : X' ⟶ X}
  {vP : P' ⟶ P}
  {vQ : Q' ⟶ Q}
  {v : S' ⟶ S}
  (hj : IsPullback vX j' j vP)
  (hk : IsPullback vX k' k vQ)
  (wP : vP ≫ p = p' ≫ v)
  (wQ : vQ ≫ q = q' ≫ v)
  {D : Type*}
  [Category* D]
  (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)
  (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX)))

/-- The dominated comparison commutes with base change, transported form -/
theorem _root_.solution {T T' : Scheme.{0}} {u : X ⟶ T} [IsOpenImmersion u]
    {b : T ⟶ Q} [IsProper b] (hb : LocallyProjective K b) (Hb : IsPullback u (𝟙 X) b k)
    {u' : X' ⟶ T'} [IsOpenImmersion u'] {b' : T' ⟶ Q'} [IsProper b'] (hb' : LocallyProjective K b')
    (Hb' : IsPullback u' (𝟙 X') b' k') {vT : T' ⟶ T} (hvb : vT ≫ b = b' ≫ vQ)
    (hu : IsPullback vX u' u vT) {f : T ⟶ S} {f' : T' ⟶ S'} (hf : f = b ≫ q) (hf' : f' = b' ≫ q')
    (wf : vT ≫ f = f' ≫ v) (e : E ⋙ lerayShriekAb u f = E ⋙ lerayShriekAb u (b ≫ q))
    (e' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb u' f' =
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb u' (b' ≫ q')) (x : D) :
    (pullPlus (smallEtalePullback v)).map
        ((eqToIso e ≪≫ lerayDominatedNatIso k q b hb u Hb E hE).hom.app x) ≫
        (lerayShriekBaseChange hk wQ).app (E.obj x) =
      (lerayShriekBaseChange hu wf).app (E.obj x) ≫
        (eqToIso e' ≪≫ lerayDominatedNatIso k' q' b' hb' u' Hb' _ hE').hom.app x := by
  subst hf hf'
  simp only [eqToIso_refl, Iso.refl_trans]
  exact lerayDominatedNatIso_baseChange (ha := hb) (ha' := hb') (H := Hb) (H' := Hb') (hj := hk)
    (hu := hu) (wA := hvb) (wP := wQ) (wAP := wf) E hE hE' x

end WeilConjectures.Etale
end

end
