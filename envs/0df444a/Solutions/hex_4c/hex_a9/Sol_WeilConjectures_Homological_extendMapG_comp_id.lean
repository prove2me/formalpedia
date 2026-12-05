-- Prove2me | solution 1 for WeilConjectures.Homological.extendMapG_comp_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:26:58.591824+00:00
-- url     : https://prove2.me/submissions/6e3a9e5f-c340-4200-847f-090d08522090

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
# Solution of `WeilConjectures.Homological.extendMapG_comp_id`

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

/-- Extension of complexes from $\mathbb N$ to $\mathbb Z$ is compatible with composition of functors -/
theorem _root_.solution {E : Type*} [Category* E] [Abelian E] (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (M : CochainComplex C ℕ) :
    extendMapG (F ⋙ G) ComplexShape.embeddingUpNat
        (𝟙 ((G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj M))) =
      (G.mapHomologicalComplex _).map
          (extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex _).obj M))) ≫
        extendMapG G ComplexShape.embeddingUpNat
          (𝟙 ((G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj M))) := by
  ext i'
  by_cases h : ∃ k, ComplexShape.embeddingUpNat.f k = i'
  · obtain ⟨k, hk⟩ := h
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    erw [extendMapG_f _ _ _ hk, extendMapG_f _ _ _ hk, extendMapG_f _ _ _ hk]
    simp only [HomologicalComplex.id_f, Functor.map_comp, Category.assoc, Functor.comp_map]
    repeat erw [Category.id_comp]
    erw [Iso.map_inv_hom_id_assoc]
    rw [show G.map (𝟙 (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj M).X k)) = 𝟙 _ from
      G.map_id _]
    erw [Category.id_comp]
  · exact (HomologicalComplex.isZero_extend_X _ _ i' (fun j hj ↦ h ⟨j, hj⟩)).eq_of_tgt _ _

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

end Resolution

end WeilConjectures.Homological
end

end
