-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_clopenPair_degreeZero_diagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:16:02.522497+00:00
-- url     : https://prove2.me/submissions/19d152c2-a74e-490c-a7da-d95b16675183

import Mathlib
import Definitions.hex_11.hex_32.Def_WeilConjectures_Etale_LerayIndependentNatIsoClopenPairDegreeZeroDiagramDefs
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Theorems.hex_22.hex_15.Thm_WeilConjectures_Etale_lerayIndependentNatIso_clopen_degreeZero_diagram
import Theorems.hex_60.hex_14.Thm_WeilConjectures_Etale_lerayIndependentNatIso_self
import Theorems.hex_41.hex_a3.Thm_WeilConjectures_Etale_lerayIndependentNatIso_trans

attribute [local instance] WeilConjectures.Etale.gnShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_clopenPair_degreeZero_diagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem cn_transport {K : Type} [Field K] [PerfectField K] {X S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) {f f' : X ⟶ S} [i1 : IsFinite f] [i1' : IsFinite f'] [r1 : IsProper f] [r1' : IsProper f']
    [g1 : IsIntegralHom f] [g1' : IsIntegralHom f'] [l1 : LocallyOfFiniteType (f ≫ w)]
    [l1' : LocallyOfFiniteType (f' ≫ w)] [TopologicalSpace.NoetherianSpace X] (hf : LocallyProjective K f)
    (hf' : LocallyProjective K f') (e : f = f') (h : 𝟙 X ≫ f = 𝟙 X ≫ f') {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)) (ν : D) :
    (lerayIndependentNatIso w (𝟙 X) f (𝟙 X) f' hf hf' h (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
        hG).hom.app ν ≫
      (derivedPush f').map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app (G.obj ν)) ≫
      (rightDerivedExactNatIso (smallEtalePushforward f')).hom.app ((Sp _ 0).obj ((shriek (𝟙 X)).obj (G.obj ν))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward f') 0).hom.app ((shriek (𝟙 X)).obj (G.obj ν)) =
    (derivedPush f).map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app (G.obj ν)) ≫
      (rightDerivedExactNatIso (smallEtalePushforward f)).hom.app ((Sp _ 0).obj ((shriek (𝟙 X)).obj (G.obj ν))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward f) 0).hom.app ((shriek (𝟙 X)).obj (G.obj ν)) ≫
      (Sp _ 0).map (eqToHom (congrArg (fun g => (smallEtalePushforward g).obj
        ((shriek (𝟙 X)).obj (G.obj ν))) e)) := by
  subst e
  obtain rfl : i1' = i1 := rfl
  obtain rfl : r1' = r1 := rfl
  obtain rfl : g1' = g1 := rfl
  obtain rfl : l1' = l1 := rfl
  obtain rfl : hf' = hf := rfl
  have hy : (lerayIndependentNatIso w (𝟙 X) f (𝟙 X) f hf' hf' h (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
      hG).hom.app ν = 𝟙 _ := by
    rw [lerayIndependentNatIso_self]; rfl
  rw [hy, Category.id_comp, eqToHom_refl, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rfl

private theorem cn_push_nat {X S : Scheme.{0}} {f f' : X ⟶ S} (e : f = f') {A B : SmallEtaleAbelianSheaf X}
    (g : A ⟶ B) :
    (smallEtalePushforward f).map g ≫ eqToHom (congrArg (fun f => (smallEtalePushforward f).obj B) e) =
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj A) e) ≫ (smallEtalePushforward f').map g := by
  subst e
  simp

private theorem cn_chase {𝒞 : Type*} [Category* 𝒞] {O0 O1 O2 RelativeModel O4 O5 O6 O7 O8 O9 O9' O10 O11 O12 O13 O14 : 𝒞}
    {I : O0 ⟶ O1} {A : O0 ⟶ O2} {B : O2 ⟶ RelativeModel} {C : RelativeModel ⟶ O1} {α : O2 ⟶ O0}
    {a1 : O0 ⟶ O4} {a2 : O4 ⟶ O5} {a3 : O5 ⟶ O6} {b1 : O2 ⟶ O7} {b2 : O7 ⟶ O8} {b3 : O8 ⟶ O9}
    {c1 : O1 ⟶ O10} {c2 : O10 ⟶ O11} {c3 : O11 ⟶ O12} {d1 : RelativeModel ⟶ O13} {d2 : O13 ⟶ O14} {d3 : O14 ⟶ O9'}
    {Sψ : O9 ⟶ O6} {Sψi : O6 ⟶ O9} {Sψ' : O9' ⟶ O12} {Sτ : O9 ⟶ O9'} {SΦ : O6 ⟶ O12}
    (hI : I = A ≫ B ≫ C) (hu2 : A ≫ α = 𝟙 _)
    (Rj : α ≫ a1 ≫ a2 ≫ a3 = b1 ≫ b2 ≫ b3 ≫ Sψ) (Rj' : C ≫ c1 ≫ c2 ≫ c3 = d1 ≫ d2 ≫ d3 ≫ Sψ')
    (Tr : B ≫ d1 ≫ d2 ≫ d3 = b1 ≫ b2 ≫ b3 ≫ Sτ) (hψ : Sψ ≫ Sψi = 𝟙 _) (hsh : Sψi ≫ Sτ ≫ Sψ' = SΦ) :
    I ≫ c1 ≫ c2 ≫ c3 = a1 ≫ a2 ≫ a3 ≫ SΦ := by
  have h1 := congrArg (fun z => A ≫ z ≫ Sψi) Rj
  simp only [Category.assoc, hψ, Category.comp_id] at h1
  rw [reassoc_of% hu2] at h1
  subst hI
  simp only [Category.assoc]
  rw [Rj', reassoc_of% Tr, ← reassoc_of% h1, hsh]

set_option backward.isDefEq.respectTransparency.types false in

/-- Change of model between two clopen finite models in degree zero -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P P' S : Scheme.{0}} (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ S) [IsFinite p] (j' : X ⟶ P') [IsOpenImmersion j'] [IsClosedImmersion j']
    (p' : P' ⟶ S) [IsFinite p'] [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (p' ≫ w)]
    [LocallyOfFiniteType ((j ≫ p) ≫ w)] [LocallyOfFiniteType ((j' ≫ p') ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hp : LocallyProjective K p) (hp' : LocallyProjective K p')
    (e : j ≫ p = j' ≫ p') {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)) (ν : D) :
    let Λ := G.obj ν
    (lerayIndependentNatIso w j p j' p' hp hp' e (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
        hG).hom.app ν ≫
      (derivedPush p').map ((exactPlusSingleNatIso (shriek j') 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward p')).hom.app ((Sp _ 0).obj ((shriek j').obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p') 0).hom.app ((shriek j').obj Λ) =
    (derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj ((shriek j).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj Λ) ≫
      (Sp _ 0).map ((smallEtalePushforward p).map ((ShriekFin.clopenIso j).hom.app Λ) ≫
        (smallEtalePushforwardComp j p).hom.app Λ ≫
        eqToHom (congrArg (fun f => (smallEtalePushforward f).obj Λ) e) ≫
        (smallEtalePushforwardComp j' p').inv.app Λ ≫
        (smallEtalePushforward p').map ((ShriekFin.clopenIso j').inv.app Λ)) := by
  intro Λ
  have h1 : LocallyProjective K (𝟙 X) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K ((j ≫ p) ≫ w) (𝟙 X)
  have hj : LocallyProjective K j :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (p ≫ w) j
  have hj' : LocallyProjective K j' :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (p' ≫ w) j'
  have hjp : LocallyProjective K (j ≫ p) := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed j hp
  have hjp' : LocallyProjective K (j' ≫ p') := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed j' hp'
  have H1 : IsPullback (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) := IsPullback.of_vert_isIso ⟨by simp⟩
  have Hj : IsPullback (𝟙 X) (𝟙 X) j j := IsKernelPair.id_of_mono j
  have Hj' : IsPullback (𝟙 X) (𝟙 X) j' j' := IsKernelPair.id_of_mono j'
  have Rj := lerayIndependentNatIso_clopen_degreeZero_diagram w j p hjp hp (by simp) h1 hj H1 Hj ((j ≫ p) ≫ w) G hG ν
  have Rj' := lerayIndependentNatIso_clopen_degreeZero_diagram w j' p' hjp' hp' (by simp) h1 hj' H1 Hj'
    ((j ≫ p) ≫ w) G hG ν
  rw [show gdShriekLimits (𝟙 X) = gnShriekLimits (𝟙 X) from rfl,
    show gdShriekLimits j = gnShriekLimits j from rfl] at Rj
  rw [show gdShriekLimits (𝟙 X) = gnShriekLimits (𝟙 X) from rfl,
    show gdShriekLimits j' = gnShriekLimits j' from rfl] at Rj'
  have Tr := cn_transport w hjp hjp' e (by simp [e]) G hG ν
  have h12 : j ≫ p = 𝟙 X ≫ (j ≫ p) := by simp
  have t1 := lerayIndependentNatIso_trans w j p (𝟙 X) (j ≫ p) j' p' hp hjp hp' h12 (by simp [e])
    (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG
  have t1 : _ = lerayIndependentNatIso w j p j' p' hp hp' e (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
      hG := t1
  have t2 := lerayIndependentNatIso_trans w (𝟙 X) (j ≫ p) (𝟙 X) (j' ≫ p') j' p' hjp hjp' hp' (by simp [e])
    (by simp) (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG
  have u2 := lerayIndependentNatIso_trans w j p (𝟙 X) (j ≫ p) j p hp hjp hp h12 (by simp)
    (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG
  rw [lerayIndependentNatIso_self] at u2
  have tI := t1.symm.trans (congrArg (Iso.trans (lerayIndependentNatIso w j p (𝟙 X) (j ≫ p) hp hjp h12
    (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG)) t2.symm)
  have hI := congrArg (fun φ => φ.hom.app ν) tI
  have e3 := congrArg (fun φ => φ.hom.app ν) u2
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app] at hI e3
  exact cn_chase (Sψi := (Sp _ 0).map ((smallEtalePushforward p).map ((ShriekFin.clopenIso j).hom.app Λ) ≫
      (smallEtalePushforwardComp j p).hom.app Λ ≫ (smallEtalePushforward (j ≫ p)).map ((shriekIdIso X).inv.app Λ)))
    hI e3 Rj Rj' Tr
    (by
      rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      congr 1
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id])
    (by
      simp only [← Functor.map_comp, Category.assoc]
      congr 1
      rw [reassoc_of% (cn_push_nat e ((shriekIdIso X).inv.app Λ)), ← Functor.map_comp_assoc,
        Iso.inv_hom_id_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp])

end WeilConjectures.Etale
end

end
