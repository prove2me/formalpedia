-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.finiteCurve_lerayShriekTopReadNatIso_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:39.415704+00:00
-- url     : https://prove2.me/submissions/2df01fda-a6d3-46e4-a568-6b8083f17390

import Mathlib
import Definitions.hex_81.hex_f0.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Theorems.hex_04.hex_80.Thm_WeilConjectures_PoincareDuality_TraceFK_topTruncationNatIso_zero_fac
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.finiteCurve_lerayShriekTopReadNatIso_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekFiniteLerayTruncationZero WeilConjectures.PoincareDuality.TraceFK.finiteShriek_isLE WeilConjectures.PoincareDuality.TraceFK.finiteShriek_isGE WeilConjectures.PoincareDuality.TraceFK.finiteLerayInput_isLE WeilConjectures.PoincareDuality.TraceFK.finiteLerayInput_isGE WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isGE WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isLE WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isGE

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Top-degree compactly supported cohomology through a finite curve -/
theorem _root_.solution
    {K : Type} [Field K] [PerfectField K]
    {U M Y Q S : Scheme.{0}}
    (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsLocallyNoetherian S] [IsProper q] (hq : LocallyProjective K q)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ 1)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (ν : ℕ) :
    let E := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    letI : ∀ ν : ℕ, (E.obj ν).IsLE 0 := constantFiniteShriek_isLE ℓ i r
    let L := E ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) 2
    let SQ := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Q) 0
    (lerayShriekTopReadNatIso k q hq 1 ℓ hd hℓ E 0
      (constantLevelShriek_isPrimary ℓ i r)).hom.app ν =
    H.map ((derivedPush q).map
      ((concentratedDiagramIso L 0).hom.app ν ≫
        SQ.map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E.obj ν)))) := by
  intro E L H SQ
  letI : ∀ ν : ℕ, (E.obj ν).IsLE 0 := constantFiniteShriek_isLE ℓ i r
  letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
  letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
  let T := DerivedCategory.Plus.TStructure.t (C := SmallEtaleAbelianSheaf Q)
  let π := (T.truncGEπ 0).app (L.obj ν)
  let b := (topTruncationNatIso L 0).hom.app ν
  let c := (exactPlusHomologyNatIso (shriek k) 0).hom.app (E.obj ν)
  have hπ : π ≫ b = (concentratedDiagramIso L 0).hom.app ν :=
    topTruncationNatIso_zero_fac L ν
  calc
    _ = H.map ((derivedPush q).map ((π ≫ b) ≫ SQ.map c)) := by
      simp only [lerayShriekTopReadNatIso, lerayShriekAbCornerNatIso,
        rightDerivedSingleHomologyNatIso, Iso.trans_hom, Iso.symm_hom,
        NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
        Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.associator_hom_app, Functor.associator_inv_app,
        Functor.rightUnitor_inv_app, Functor.rightUnitor_hom_app,
        asIso_hom, Iso.refl_hom, NatTrans.id_app, Functor.map_comp,
        Category.id_comp, Category.comp_id, Category.assoc] <;> rfl
    _ = _ := congrArg (fun f => H.map ((derivedPush q).map (f ≫ SQ.map c))) hπ

end WeilConjectures.PoincareDuality.TraceFK
end

end
