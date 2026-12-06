-- Prove2me | solution 1 for WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare_strict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:19.034708+00:00
-- url     : https://prove2.me/submissions/a6cf41f7-82d9-4f14-be80-dff0830f751b

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_ef.hex_3e.Def_WeilConjectures_CurveTrace_DerivedStrictSquare
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Theorems.hex_f5.hex_9f.Thm_WeilConjectures_CurveTrace_DerivedResolution_viaResolutionPlusIso_compare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare_strict`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (K L : CochainComplex.Plus C)
  (s : singlePlus A ⟶ K) (t : singlePlus A ⟶ L) [QuasiIso s.hom] [QuasiIso t.hom]
  (φ : K ⟶ L) (hφ : s ≫ φ = t) (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]

include hφ in
/-- Comparison through acyclic resolutions, read in the full derived category -/
theorem _root_.solution :
    (DerivedCategory.Plus.ι.mapIso (viaResolutionPlusIso K s F) ≪≫
        (DerivedCategory.quotientCompQhIso D).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj)).hom ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom) =
    (DerivedCategory.Plus.ι.mapIso (viaResolutionPlusIso L t F) ≪≫
        (DerivedCategory.quotientCompQhIso D).app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)).hom := by
  have hf := functorHomotopyPlusIso_map F φ
  simp only [functorHomotopyPlusIso_hom, Category.comp_id, Category.id_comp] at hf
  have hc := viaResolutionPlusIso_compare K L s t φ hφ F
  rw [hf] at hc
  have hd := derived_strict_square (C := D)
    (K := F.mapCochainComplexPlus.obj K) (L := F.mapCochainComplexPlus.obj L)
    (viaResolutionPlusIso K s F) (viaResolutionPlusIso L t F)
    (𝟙 _) (F.mapCochainComplexPlus.map φ) (by
      simpa only [Category.id_comp] using hc.symm)
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.mapCochainComplexPlus,
    ObjectProperty.lift, CochainComplex.Plus.ι, Functor.comp_obj, Functor.comp_map,
    ObjectProperty.ι_obj, ObjectProperty.ι_map, ObjectProperty.homMk_hom,
    ObjectProperty.FullSubcategory.id_hom] using hd.symm

end WeilConjectures.CurveTrace.DerivedResolution
end

end
