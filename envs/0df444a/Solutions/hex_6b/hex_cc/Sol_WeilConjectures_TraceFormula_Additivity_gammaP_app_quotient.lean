-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Additivity.gammaP_app_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:19.152999+00:00
-- url     : https://prove2.me/submissions/9cfcd245-6d54-4ce0-a338-06c9e4a51deb

import Mathlib
import Definitions.hex_de.hex_c1.Def_WeilConjectures_TraceFormula_AdditivityLinkTheta

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Additivity.gammaP_app_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj

section Rho

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive] [F'.Additive]
  (γ : F ⟶ P ⋙ F')

omit [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D] in
set_option backward.isDefEq.respectTransparency false in

/-- The derived comparison map on a complex is induced by the termwise map -/
theorem _root_.solution (L : CochainComplex.Plus C) :
    (gammaP P γ).app ((HomotopyCategory.Plus.quotient C).obj L) =
      (HomotopyCategory.Plus.quotient D).map (gammaPlus P γ L) := by
  apply (HomotopyCategory.Plus.ι D).map_injective
  have h := congr_app (whiskerRight_gammaP P γ) ((HomotopyCategory.Plus.quotient C).obj L)
  refine h.trans ?_
  have h' := congr_app (whiskerLeft_gammaH P γ) L.obj
  simp only [gammaPAux, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  erw [h']
  simp [gammaHAux, ObjectProperty.liftCompιIso]
  simp only [Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_hom,
    Quotient.lift.isLift_inv]
  change 𝟙 _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ (F'.mapHomotopyCategory (ComplexShape.up ℤ)).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Category.comp_id]

end Rho

section RhoCx

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

variable [EnoughInjectives C] [EnoughInjectives C'] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive]
  [F'.Additive] (γ : F ⟶ P ⋙ F')

end RhoCx

section CompIso

variable {C₁ C₂ D : Type*}
  [Category* C₁]
  [Category* C₂]
  [Category* D]
  [Abelian C₁]
  [Abelian C₂]
  [Abelian D]
  [HasDerivedCategory C₁]
  [HasDerivedCategory C₂]
  [HasDerivedCategory D]
  [EnoughInjectives C₁]
  [EnoughInjectives C₂]
  (F : C₁ ⥤ C₂)
  [F.Additive]
  [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]
  (Γ₂ : C₂ ⥤ D)
  [Γ₂.Additive]
  (Γ₁ : C₁ ⥤ D)
  [Γ₁.Additive]

end CompIso

end WeilConjectures.TraceFormula.Additivity
end

end
