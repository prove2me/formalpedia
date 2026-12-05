-- Prove2me | solution 1 for WeilConjectures.Homological.resolutionBaseChange_extend
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:27:08.32051+00:00
-- url     : https://prove2.me/submissions/b7f37fe6-fc52-4c32-9b40-7c0e161992f4

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.resolutionBaseChange_extend`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (ψZ extendMapG extendMapG_f)

namespace WeilConjectures.Homological

section Complexes


variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

end Complexes

section Resolution

variable {A B C D : Type*}
  [Category* A]
  [Category* B]
  [Category* C]
  [Category* D]
  [Abelian A]
  [Abelian B]
  [Abelian C]
  [Abelian D]
  [HasDerivedCategory A]
  [HasDerivedCategory B]
  [HasDerivedCategory C]
  [HasDerivedCategory D]
  [EnoughInjectives A]
  [EnoughInjectives B]
  [EnoughInjectives D]
  {L₁ : A ⥤ B}
  {R₁ : B ⥤ A}
  {L₂ : C ⥤ D}
  {R₂ : D ⥤ C}
  {P : A ⥤ C}
  {P' : B ⥤ D}
  [L₁.Additive]
  [R₁.Additive]
  [L₂.Additive]
  [R₂.Additive]
  [P.Additive]
  [P'.Additive]
  [PreservesFiniteLimits L₁]
  [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂]
  [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects]
  [P'.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁)
  (adj₂ : L₂ ⊣ R₂)
  (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
  {X : A}
  (R : InjectiveResolution X)
  (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D] [R₁.Additive] [R₂.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects] in

/-- The termwise base change map on resolutions commutes with extension from $\mathbb N$ to $\mathbb Z$ -/
theorem _root_.solution :
    ((NatTrans.mapHomologicalComplex ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app
          R.cochainComplex ≫
        (P'.mapHomologicalComplex (ComplexShape.up ℤ)).map (ψZ L₁ R R' ψ)) ≫
      extendMapG P' ComplexShape.embeddingUpNat
        (𝟙 ((P'.mapHomologicalComplex _).obj R'.cocomplex)) =
    extendMapG (P ⋙ L₂) ComplexShape.embeddingUpNat
        (𝟙 ((L₂.mapHomologicalComplex _).obj ((P.mapHomologicalComplex _).obj R.cocomplex))) ≫
      HomologicalComplex.extendMap
        ((NatTrans.mapHomologicalComplex ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℕ)).app
            R.cocomplex ≫ (P'.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)
        ComplexShape.embeddingUpNat := by
  apply HomologicalComplex.hom_ext
  intro i'
  by_cases hi : ∃ i, ComplexShape.embeddingUpNat.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapHomologicalComplex_map_f]
    erw [extendMapG_f _ _ _ rfl, extendMapG_f _ _ _ rfl, extendMapG_f _ _ _ rfl,
      HomologicalComplex.extendMap_f _ _ rfl]
    simp only [HomologicalComplex.id_f, HomologicalComplex.comp_f,
      NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplex_map_f,
      Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    repeat erw [Category.id_comp]
    erw [Iso.inv_hom_id_assoc]
    have hn := ((mateEquiv adj₁ adj₂).symm ε.hom).naturality
      (R.cocomplex.extendXIso ComplexShape.embeddingUpNat
        (rfl : ComplexShape.embeddingUpNat.f i = ComplexShape.embeddingUpNat.f i)).hom
    erw [reassoc_of% hn]
    rfl
  · exact IsZero.eq_of_tgt (HomologicalComplex.isZero_extend_X _
      ComplexShape.embeddingUpNat i' (fun j hj ↦ hi ⟨j, hj⟩)) _ _

end Resolution

end WeilConjectures.Homological
end

end
