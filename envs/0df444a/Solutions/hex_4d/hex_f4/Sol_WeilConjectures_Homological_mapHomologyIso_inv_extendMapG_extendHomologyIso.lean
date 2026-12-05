-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomologyIso_inv_extendMapG_extendHomologyIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:53.905241+00:00
-- url     : https://prove2.me/submissions/7e471ca7-8f74-4e5e-b056-3180c70cdc08

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray
import Theorems.hex_b6.hex_8e.Thm_WeilConjectures_TraceFormula_Proj_sc_map_liftCycles_homologypi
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
# Solution of `WeilConjectures.Homological.mapHomologyIso_inv_extendMapG_extendHomologyIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (ψZ extendMapG extendMapG_f sc_map_liftCycles_homologypi)
open WeilConjectures.TraceFormula.Finiteness (homologyMapExactIso)

namespace WeilConjectures.Homological

section Complexes


variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Cohomology of an extended complex under an exact functor -/
theorem _root_.solution (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (N : CochainComplex C ℕ) (n : ℕ) :
    ((HomologicalComplex.sc (N.extend ComplexShape.embeddingUpNat) (n : ℤ)).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap
          (extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex _).obj N)))
          (n : ℤ) ≫
        (((F.mapHomologicalComplex _).obj N).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).hom =
      F.map ((N.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom) ≫
        (homologyMapExactIso F N n).inv := by
  have hid : ∀ (S : ShortComplex C) [S.HasHomology], S.liftCycles S.iCycles S.iCycles_g = 𝟙 _ := by
    intro S _
    rw [← cancel_mono S.iCycles, ShortComplex.liftCycles_i, Category.id_comp]

  have h1 := WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi F (HomologicalComplex.sc (N.extend ComplexShape.embeddingUpNat) (n : ℤ))
    (HomologicalComplex.sc (N.extend ComplexShape.embeddingUpNat) (n : ℤ)).iCycles
    (HomologicalComplex.sc (N.extend ComplexShape.embeddingUpNat) (n : ℤ)).iCycles_g
  rw [hid, Category.id_comp] at h1

  have h2 := WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi F (HomologicalComplex.sc N n)
    (HomologicalComplex.sc N n).iCycles (HomologicalComplex.sc N n).iCycles_g
  rw [hid, Category.id_comp] at h2
  apply (cancel_epi (F.map ((N.extend ComplexShape.embeddingUpNat).homologyπ (n : ℤ)))).mp
  erw [reassoc_of% h1]
  rw [← F.map_comp_assoc, HomologicalComplex.homologyπ_extendHomologyIso_hom,
    F.map_comp_assoc ((N.extendCyclesIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ))
      rfl).hom)]
  erw [h2]
  erw [ShortComplex.homologyπ_naturality_assoc, ShortComplex.liftCycles_comp_cyclesMap_assoc]
  erw [HomologicalComplex.homologyπ_extendHomologyIso_hom]
  rw [ShortComplex.comp_liftCycles_assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((HomologicalComplex.sc N n).map F).iCycles, ShortComplex.liftCycles_i,
    Category.assoc]
  erw [HomologicalComplex.extendCyclesIso_hom_iCycles, ShortComplex.liftCycles_i_assoc]
  rw [HomologicalComplex.shortComplexFunctor_map_τ₂]
  erw [extendMapG_f F ComplexShape.embeddingUpNat _ (rfl : ComplexShape.embeddingUpNat.f n = (n : ℤ))]
  simp only [HomologicalComplex.id_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [Category.comp_id]
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  exact (HomologicalComplex.extendCyclesIso_hom_iCycles N ComplexShape.embeddingUpNat rfl).symm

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
