-- Prove2me | solution 1 for WeilConjectures.Etale.lerayThroughOpenIso_degreeZero_diagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:08.463391+00:00
-- url     : https://prove2.me/submissions/8191e7b2-fb69-4860-824a-34848311c6a8

import Mathlib
import Definitions.hex_ca.hex_ad.Def_WeilConjectures_Etale_LerayThroughOpenIsoDegreeZeroDiagramDefs
import Theorems.hex_71.hex_9e.Thm_WeilConjectures_Etale_derivedPushComposition_single_finite
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app
import Theorems.hex_88.hex_12.Thm_WeilConjectures_Etale_openExchange_degreeZero_core_diagram

attribute [local instance] WeilConjectures.Etale.gdoShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayThroughOpenIso_degreeZero_diagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem cdo_chase {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (R : 𝒞 ⥤ 𝒟)
    {W₀ W₁ Z₀ Z₁ Z₂ Z₃ : 𝒟} {y₀ y₁ y₂ y₀' y₃ : 𝒞}
    (e : W₀ ⟶ W₁) (dJ : W₀ ⟶ R.obj y₀) (dS : W₁ ⟶ R.obj y₀') (bε : y₀ ⟶ y₀') (bεi : y₀' ⟶ y₀)
    (ci : y₀ ⟶ y₁) (cs : y₁ ⟶ y₂) (ub₁ : y₀' ⟶ y₃) (ub₂ : y₃ ⟶ y₂)
    (uq₁ : R.obj y₂ ⟶ Z₀) (uq₂ : Z₀ ⟶ Z₁) (r₁ : W₁ ⟶ Z₂) (r₂ : Z₂ ⟶ Z₃) (r₃ : Z₃ ⟶ Z₁)
    (hεε : bε ≫ bεi = 𝟙 _)
    (h4 : e ≫ dS = dJ ≫ R.map bε)
    (h2 : bεi ≫ ci ≫ cs = ub₁ ≫ ub₂)
    (h3 : dS ≫ R.map (ub₁ ≫ ub₂) ≫ uq₁ ≫ uq₂ = r₁ ≫ r₂ ≫ r₃) :
    (dJ ≫ R.map ci) ≫ R.map cs ≫ uq₁ ≫ uq₂ = e ≫ r₁ ≫ r₂ ≫ r₃ := by
  have h2' : ci ≫ cs = bε ≫ ub₁ ≫ ub₂ := by rw [← h2, reassoc_of% hεε]
  rw [Category.assoc, ← R.map_comp_assoc, h2', R.map_comp_assoc, ← reassoc_of% h4, h3]

set_option backward.isDefEq.respectTransparency.types false in

/-- The comparison through an open subset for a finite square in degree zero -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X T P Y Q S : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P) [IsOpenImmersion t]
    (s : T ⟶ Y) [IsFinite s] (b : P ⟶ Q) [IsFinite b] (hb : LocallyProjective K b)
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t s b k) (q : Q ⟶ S) [IsFinite q] {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)) (ν : D) :
    let E' := (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb v s
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : D, (L.obj ν).IsLE 0 := fun y => finiteLerayInput_isLE v s k (G.obj y)
    letI : ∀ ν : D, (L.obj ν).IsGE 0 := fun y => finiteLerayInput_isGE v s k (G.obj y)
    let Λ := G.obj ν
    let F := (shriek (v ≫ t)).obj Λ
    (lerayThroughOpenIso t s b hb k H v q (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) hG).hom.app ν ≫
      (derivedPush q).map ((concentratedDiagramIso L 0).hom.app ν ≫
        (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
          (shriek k).map ((shriekHigherNatIso v s (2 * 0)).hom.app Λ) ≫ (sq10Exchange v t s b k H).app Λ)) ≫
      (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((smallEtalePushforward b).obj F)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((smallEtalePushforward b).obj F) =
    (derivedPush (b ≫ q)).map ((exactPlusSingleNatIso (shriek (v ≫ t)) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward (b ≫ q))).hom.app ((Sp _ 0).obj F) ≫
      (exactPlusSingleNatIso (smallEtalePushforward (b ≫ q)) 0).hom.app F ≫
      (Sp _ 0).map ((smallEtalePushforwardComp b q).inv.app F) := by
  intro E' L Λ F
  have h1 := lerayThroughOpenIso_hom_app t s b hb k H v q (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0)
    hG ν
  have h2 := openExchange_degreeZero_core_diagram (K := K) v t s b hb k H G hG ν
  have h3 := derivedPushComposition_single_finite b q F
  have h4 := (derivedPushCompositionNatIso b q).hom.naturality
    ((exactPlusSingleNatIso (shriek (v ≫ t)) 0).hom.app Λ)
  have hεε := (derivedPush b).map_comp ((exactPlusSingleNatIso (shriek (v ≫ t)) 0).hom.app Λ)
    ((exactPlusSingleNatIso (shriek (v ≫ t)) 0).inv.app Λ)
  rw [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id] at hεε
  rw [h1]
  exact cdo_chase (derivedPush q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hεε.symm h4 h2 h3

end WeilConjectures.Etale
end

end
