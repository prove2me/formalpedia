-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T15:10:41.508506+00:00
-- url     : https://prove2.me/submissions/beb64f87-f24d-45dc-916a-e4b846cf34d1

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_4f.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteHomNaturalTransformation
import Theorems.hex_a5.hex_d6.Thm_WeilConjectures_CurveTrace_FiniteHom_comparison_composition
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M)
  {F H : C ⥤ D} [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits H] (α : F ⟶ H)

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.comparison_transformation (A : Action C G) :
    α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ H A).hom =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map (WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A) := by
  apply (cancel_mono (kernel.ι (WeilConjectures.CurveTrace.FiniteHom.relationMap σ ((H.mapAction G).obj A)))).1
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, WeilConjectures.CurveTrace.FiniteHom.map_ι_π]
  change α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ H A).hom ≫
      kernel.ι (WeilConjectures.CurveTrace.FiniteHom.relationMap σ ((H.mapAction G).obj A)) ≫ Pi.π (fun _ : M => H.obj A.V) i =
    (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ kernel.ι (WeilConjectures.CurveTrace.FiniteHom.relationMap σ ((F.mapAction G).obj A)) ≫
      Pi.π (fun _ : M => F.obj A.V) i ≫ α.app A.V
  rw [WeilConjectures.CurveTrace.FiniteHom.comparisonIso_π, WeilConjectures.CurveTrace.FiniteHom.comparisonIso_π_assoc]
  exact (α.naturality (kernel.ι (WeilConjectures.CurveTrace.FiniteHom.relationMap σ A) ≫ Pi.π (fun _ : M => A.V) i)).symm

end WeilConjectures.CurveTrace.FiniteHom

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] comp_preservesFiniteLimits

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M)
  (F : C ⥤ D) (T : C ⥤ E) (S : E ⥤ D)
  [F.Additive] [T.Additive] [S.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits T] [PreservesFiniteLimits S]
  (α : F ⟶ T ⋙ S) (A : Action C G)

theorem _root_.solution :
    (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ S.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom) ≫
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S ((T.mapAction G).obj A)).hom =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map
        (WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A ≫ (Functor.mapActionComp G T S).hom.app A) := by
  calc
    _ = α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
        (S.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom ≫
          (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S ((T.mapAction G).obj A)).hom) := Category.assoc _ _ _
    _ = α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
        ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (T ⋙ S) A).hom ≫
          (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((Functor.mapActionComp G T S).hom.app A)) :=
      congrArg (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ ·) (WeilConjectures.CurveTrace.FiniteHom.comparison_composition σ T S A)
    _ = (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (T ⋙ S) A).hom) ≫
        (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((Functor.mapActionComp G T S).hom.app A) := (Category.assoc _ _ _).symm
    _ = ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map (WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A)) ≫
        (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((Functor.mapActionComp G T S).hom.app A) :=
      congrArg (· ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((Functor.mapActionComp G T S).hom.app A))
        (WeilConjectures.CurveTrace.FiniteHom.comparison_transformation σ α A)
    _ = _ := (Category.assoc _ _ _).trans
      (congrArg ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ ·) ((WeilConjectures.CurveTrace.FiniteHom.functor σ).map_comp _ _).symm)

end WeilConjectures.CurveTrace.FiniteHom

end

end
