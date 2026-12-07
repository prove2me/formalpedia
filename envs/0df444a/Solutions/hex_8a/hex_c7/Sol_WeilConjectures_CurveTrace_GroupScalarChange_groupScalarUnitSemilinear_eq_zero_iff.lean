-- Prove2me | solution 1 for WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.604425+00:00
-- url     : https://prove2.me/submissions/1f2ea18a-8842-4ded-aefc-817e73358afb

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_2a.hex_14.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
import Definitions.hex_cd.hex_0c.Def_WeilConjectures_CurveTrace_PerfectZModGroupSemilinearMap
import Definitions.hex_e2.hex_fb.Def_WeilConjectures_CurveTrace_PerfectZModScalarCokernel
import Definitions.hex_42.hex_75.Def_WeilConjectures_CurveTrace_PerfectZModScalarTensorQuotient
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n)

theorem _root_.WeilConjectures.CurveTrace.zmodScalarExtensionUnit_eq_zero_iff (N : ModuleCat.{1} (ZMod n)) (x : N) :
    WeilConjectures.CurveTrace.zmodScalarExtensionUnit h N x = 0 ↔ ∃ y : N, m • y = x := by
  letI := (ZMod.castHom h (ZMod m)).toAlgebra
  change (1 : ZMod m) ⊗ₜ[ZMod n] x = 0 ↔ _
  exact WeilConjectures.CurveTrace.zmodScalarTensorUnit_eq_zero_iff h N x

namespace GroupScalarChange

variable (G : Type) [Monoid G] (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G))

theorem _root_.solution (x : N) :
    WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G N x = 0 ↔ ∃ y : N, m • y = x := by
  let a := (WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso (ZMod n) G).app N
  let b := (WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso (ZMod n) G (ZMod m) (ZMod.castHom h (ZMod m))).app N
  let ea := a.addCommGroupIsoToAddEquiv
  let eb := b.addCommGroupIsoToAddEquiv
  have hp := ConcreteCategory.congr_hom (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_target h G N) x
  change b.hom (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G N x) =
    WeilConjectures.CurveTrace.zmodScalarExtensionUnit h ((WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).obj N) (a.hom x) at hp
  change eb (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G N x) =
    WeilConjectures.CurveTrace.zmodScalarExtensionUnit h ((WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).obj N) (ea x) at hp
  calc
    WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G N x = 0 ↔ eb (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G N x) = 0 :=
      (map_eq_zero_iff eb eb.injective).symm
    _ ↔ WeilConjectures.CurveTrace.zmodScalarExtensionUnit h ((WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).obj N) (ea x) = 0 := by rw [hp]
    _ ↔ ∃ y : (WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor (ZMod n) G).obj N, m • y = ea x :=
      WeilConjectures.CurveTrace.zmodScalarExtensionUnit_eq_zero_iff h _ _
    _ ↔ ∃ y : N, m • y = x := by
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨ea.symm y, ?_⟩
        apply ea.injective
        rw [map_nsmul, ea.apply_symm_apply]
        exact hy
      · rintro ⟨y, hy⟩
        refine ⟨ea y, ?_⟩
        exact (map_nsmul ea m y).symm.trans (congrArg ea hy)

end GroupScalarChange

end WeilConjectures.CurveTrace

end

end
