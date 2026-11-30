-- Prove2me | solution 1 for LateralTheory.E.LimIntPf.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:23.455498+00:00
-- url     : https://prove2.me/submissions/79c8255d-8060-47e7-b2af-129fe56d1323

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_e7.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LimIntPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.CoverCut
open LateralTheory LateralTheory.E LateralTheory.E.LimIntPf
namespace LateralTheory.E.LimIntPf
theorem _root_.solution {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hw : f ≫ g = h) (U : Z.Opens) (V₁ : Y.Opens)
    (W₁ W : X.Opens) (e1 : V₁ ≤ g ⁻¹ᵁ U) (e2 : W₁ ≤ f ⁻¹ᵁ V₁) (e3 : W ≤ W₁) (e : W ≤ h ⁻¹ᵁ U) (x : Γ(Z, U)) :
    X.presheaf.map (homOfLE e3).op (f.appLE V₁ W₁ e2 (g.appLE U V₁ e1 x)) = h.appLE U W e x := by
  subst hw
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE_assoc,
    Scheme.Hom.appLE_map]
end LateralTheory.E.LimIntPf
