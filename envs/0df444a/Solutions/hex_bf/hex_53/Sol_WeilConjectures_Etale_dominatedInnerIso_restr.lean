-- Prove2me | solution 1 for WeilConjectures.Etale.dominatedInnerIso_restr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:56:53.4401+00:00
-- url     : https://prove2.me/submissions/51133a01-a828-4937-abcc-c3e81b1b1124

import Mathlib
import Definitions.hex_5e.hex_37.Def_WeilConjectures_Etale_DominatedInnerIsoHeavy
import Theorems.hex_b1.hex_79.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_id_hom_app

attribute [local instance] WeilConjectures.Etale.sq1bShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.dominatedInnerIso_restr`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram)
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
local notation "sPI" => WeilConjectures.PoincareDuality.TraceFK.shriekPushId

private theorem chainB {C₀ : Type*} [Category* C₀] {A B C Dd : C₀} {η₁ : A ⟶ B} {f : B ⟶ C}
    {g : C ⟶ Dd} {i : Dd ⟶ Dd} {r : A ⟶ Dd} (hi : i = 𝟙 Dd) (hn : η₁ ≫ f ≫ g = r) :
    η₁ ≫ f ≫ g ≫ i = r := by
  rw [hi, Category.comp_id, hn]

variable {K : Type} [Field K] [PerfectField K] {X P T : Scheme.{0}}
  (j : X ⟶ P) [IsOpenImmersion j] (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
  (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

/-- Restricted reading of the inner dominated comparison -/
theorem _root_.solution (x : D) :
    (pullPlus (restr j)).map ((dominatedInnerIso j a ha u H E hE).hom.app x) =
      (pullPlus (restr j)).map (eqToHom (by simp only [Category.id_comp] :
          (lerayShriekAb u a).obj (E.obj x) = (lerayShriekAb ((𝟙 X) ≫ u) a).obj (E.obj x))) ≫
        (lOR u (𝟙 X) a j H (𝟙 X)).hom.app (E.obj x) ≫ (sPI X).hom.app (E.obj x) ≫
          (oSA j).unit.app (E.obj x) := by
  have hb := lerayOpenExchangeNatIso_id_hom_app j a ha u H E hE x
  have hε : IsIso ((oSA j).counit.app ((lerayShriekAb ((𝟙 X) ≫ u) a).obj (E.obj x))) := by
    have h0 : IsIso ((lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).hom.app x) :=
      inferInstance
    rw [hb] at h0
    exact IsIso.of_isIso_comp_left
      ((pullPlus (shriek j)).map ((lOR u (𝟙 X) a j H (𝟙 X)).inv.app (E.obj x))) _
  have hinv : (lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).inv.app x =
      inv ((oSA j).counit.app ((lerayShriekAb ((𝟙 X) ≫ u) a).obj (E.obj x))) ≫
        (pullPlus (shriek j)).map ((lOR u (𝟙 X) a j H (𝟙 X)).hom.app (E.obj x)) := by
    rw [← cancel_epi ((lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).hom.app x),
      Iso.hom_inv_id_app, hb, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app]
    exact (CategoryTheory.Functor.map_id (pullPlus (shriek j))
      ((lerayShriekAb (𝟙 X) (𝟙 X)).obj (E.obj x))).symm
  have hη : (pullPlus (restr j)).map
      (inv ((oSA j).counit.app ((lerayShriekAb ((𝟙 X) ≫ u) a).obj (E.obj x)))) =
      (oSA j).unit.app ((pullPlus (restr j)).obj ((lerayShriekAb ((𝟙 X) ≫ u) a).obj (E.obj x))) := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_inv_hom_id ((oSA j).right_triangle_components _)
  have hn := (oSA j).unit.naturality
    ((lOR u (𝟙 X) a j H (𝟙 X)).hom.app (E.obj x) ≫ (sPI X).hom.app (E.obj x))
  simp only [Functor.id_map, Functor.comp_map, Functor.map_comp, Category.assoc] at hn
  simp only [dominatedInnerIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, eqToIso.inv,
    eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.rightUnitor_hom_app,
    Category.id_comp, Functor.map_comp, hinv, hη, Category.assoc]
  congr 1
  exact chainB (by erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl) hn.symm

end WeilConjectures.Etale
end

end
