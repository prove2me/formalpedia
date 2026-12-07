-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FiniteHom.comparison_composition
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.636764+00:00
-- url     : https://prove2.me/submissions/88f23502-8daa-45f3-9e7f-18b25592d0bd

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_18.hex_fd.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEvaluation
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

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.evaluation_hom_ext {A : Action C G} {B : C} {a b : B ⟶ (WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A}
    (h : ∀ i, a ≫ WeilConjectures.CurveTrace.FiniteHom.evaluation σ A i = b ≫ WeilConjectures.CurveTrace.FiniteHom.evaluation σ A i) : a = b := by
  apply (cancel_mono (kernel.ι (WeilConjectures.CurveTrace.FiniteHom.relationMap σ A))).1
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Category.assoc]
  exact h i

@[reassoc] theorem _root_.WeilConjectures.CurveTrace.FiniteHom.map_evaluation {A B : Action C G} (f : A ⟶ B) (i : M) :
    (WeilConjectures.CurveTrace.FiniteHom.functor σ).map f ≫ WeilConjectures.CurveTrace.FiniteHom.evaluation σ B i = WeilConjectures.CurveTrace.FiniteHom.evaluation σ A i ≫ f.hom :=
  WeilConjectures.CurveTrace.FiniteHom.map_ι_π σ f i

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

@[reassoc] theorem _root_.WeilConjectures.CurveTrace.FiniteHom.comparison_evaluation (A : Action C G) (i : M) :
    (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ WeilConjectures.CurveTrace.FiniteHom.evaluation σ ((F.mapAction G).obj A) i =
      F.map (WeilConjectures.CurveTrace.FiniteHom.evaluation σ A i) := WeilConjectures.CurveTrace.FiniteHom.comparisonIso_π σ F A i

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
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits H]

theorem _root_.solution (A : Action C G) :
    H.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ H ((F.mapAction G).obj A)).hom =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (F ⋙ H) A).hom ≫
        (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((Functor.mapActionComp G F H).hom.app A) := by
  apply WeilConjectures.CurveTrace.FiniteHom.evaluation_hom_ext σ
  intro i
  calc
    _ = H.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ H.map (WeilConjectures.CurveTrace.FiniteHom.evaluation σ ((F.mapAction G).obj A) i) :=
      (Category.assoc _ _ _).trans
        (congrArg (H.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ ·) (WeilConjectures.CurveTrace.FiniteHom.comparison_evaluation σ H _ i))
    _ = H.map (F.map (WeilConjectures.CurveTrace.FiniteHom.evaluation σ A i)) :=
      (H.map_comp _ _).symm.trans (congrArg H.map (WeilConjectures.CurveTrace.FiniteHom.comparison_evaluation σ F A i))
    _ = (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (F ⋙ H) A).hom ≫
        WeilConjectures.CurveTrace.FiniteHom.evaluation σ (((F ⋙ H).mapAction G).obj A) i :=
      (WeilConjectures.CurveTrace.FiniteHom.comparison_evaluation σ (F ⋙ H) A i).symm
    _ = _ := by
      have e : (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((Functor.mapActionComp G F H).hom.app A) ≫
          WeilConjectures.CurveTrace.FiniteHom.evaluation σ ((H.mapAction G).obj ((F.mapAction G).obj A)) i =
        WeilConjectures.CurveTrace.FiniteHom.evaluation σ (((F ⋙ H).mapAction G).obj A) i :=
        (WeilConjectures.CurveTrace.FiniteHom.map_evaluation σ ((Functor.mapActionComp G F H).hom.app A) i).trans (Category.comp_id _)
      exact ((Category.assoc _ _ _).trans
        (congrArg ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (F ⋙ H) A).hom ≫ ·) e)).symm

end WeilConjectures.CurveTrace.FiniteHom

end

end
