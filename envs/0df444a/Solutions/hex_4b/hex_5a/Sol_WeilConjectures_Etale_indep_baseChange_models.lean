-- Prove2me | solution 1 for WeilConjectures.Etale.indep_baseChange_models
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:15.897157+00:00
-- url     : https://prove2.me/submissions/92d4682f-e484-43a6-b974-ca116c834978

import Mathlib
import Theorems.hex_90.hex_b0.Thm_WeilConjectures_Etale_dom_baseChange_transported
import Theorems.hex_60.hex_ff.Thm_WeilConjectures_Etale_indep_baseChange_abstract2
import Theorems.hex_5a.hex_64.Thm_WeilConjectures_Etale_lerayDominatedNatIso_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.indep_baseChange_models`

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

/-- The change-of-model isomorphism through a common refinement commutes with base change -/
theorem _root_.solution {T T' : Scheme.{0}} {u : X ⟶ T} [IsOpenImmersion u] {a : T ⟶ P} [IsProper a]
    {b : T ⟶ Q} [IsProper b] (ha : LocallyProjective K a) (hb : LocallyProjective K b)
    (Ha : IsPullback u (𝟙 X) a j) (Hb : IsPullback u (𝟙 X) b k) (hab : a ≫ p = b ≫ q)
    {u' : X' ⟶ T'} [IsOpenImmersion u'] {a' : T' ⟶ P'} [IsProper a'] {b' : T' ⟶ Q'} [IsProper b']
    (ha' : LocallyProjective K a') (hb' : LocallyProjective K b')
    (Ha' : IsPullback u' (𝟙 X') a' j') (Hb' : IsPullback u' (𝟙 X') b' k') (hab' : a' ≫ p' = b' ≫ q')
    {vT : T' ⟶ T} (hva : vT ≫ a = a' ≫ vP) (hvb : vT ≫ b = b' ≫ vQ) (hu : IsPullback vX u' u vT)
    (I : E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb k q)
    (I' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb j' p' ≅
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb k' q')
    (e : E ⋙ lerayShriekAb u (a ≫ p) = E ⋙ lerayShriekAb u (b ≫ q))
    (e' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb u' (a' ≫ p') =
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb u' (b' ≫ q'))
    (hI : I = (lerayDominatedNatIso j p a ha u Ha E hE).symm ≪≫ eqToIso e ≪≫
      lerayDominatedNatIso k q b hb u Hb E hE)
    (hI' : I' = (lerayDominatedNatIso j' p' a' ha' u' Ha' _ hE').symm ≪≫
      eqToIso e' ≪≫
      lerayDominatedNatIso k' q' b' hb' u' Hb' _ hE') (x : D) :
    (pullPlus (smallEtalePullback v)).map (I.hom.app x) ≫ (lerayShriekBaseChange hk wQ).app (E.obj x) =
      (lerayShriekBaseChange hj wP).app (E.obj x) ≫ I'.hom.app x := by
  have wAPa : vT ≫ (a ≫ p) = (a' ≫ p') ≫ v := by
    rw [← Category.assoc, hva, Category.assoc, wP, Category.assoc]
  have ga := lerayDominatedNatIso_baseChange (ha := ha) (ha' := ha') (H := Ha) (H' := Ha') (hj := hj)
    (hu := hu) (wA := hva) (wP := wP) (wAP := wAPa) E hE hE' x
  have gc := dom_baseChange_transported k q k' q' hk wQ E hE hE' hb Hb hb' Hb' hvb hu hab hab' wAPa e e' x
  exact indep_baseChange_abstract2 E (pullPlus (smallEtalePullback vX)) (pullPlus (smallEtalePullback v))
    I I' (lerayDominatedNatIso j p a ha u Ha E hE) (eqToIso e ≪≫ lerayDominatedNatIso k q b hb u Hb E hE)
    (lerayDominatedNatIso j' p' a' ha' u' Ha' _ hE') (eqToIso e' ≪≫ lerayDominatedNatIso k' q' b' hb' u' Hb' _ hE')
    hI hI' x (lerayShriekBaseChange hj wP) (lerayShriekBaseChange hk wQ) (lerayShriekBaseChange hu wAPa) ga gc

end WeilConjectures.Etale
end

end
