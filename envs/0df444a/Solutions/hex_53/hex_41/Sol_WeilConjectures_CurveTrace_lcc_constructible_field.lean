-- Prove2me | solution 1 for WeilConjectures.CurveTrace.lcc_constructible_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:53:15.686039+00:00
-- url     : https://prove2.me/submissions/9941385e-7a42-4e5f-a661-94c42178e6d0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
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
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Theorems.hex_e8.hex_c4.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pullback_stratum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.lcc_constructible_field`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem exists_stratification_of_isAffine {Y : Scheme.{u}} [IsAffine Y]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    ∃ S : ConstructibleEtaleStratification Y,
      ∀ k : S.ι, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj G) := by
  let U : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  obtain ⟨S, hS⟩ := hG U
  let q : Y ⟶ U.1.toScheme := Y.topIso.inv
  refine ⟨S.pullback q, fun k ↦ ?_⟩
  have h := isFiniteLocallyConstant_pullback_stratum q S hS k
  have hq : q ≫ U.1.ι = 𝟙 Y := Y.toIso_inv_ι
  let e : (smallEtalePullback q).obj ((smallEtalePullback U.1.ι).obj G) ≅ G :=
    ((smallEtalePullbackComp q U.1.ι).app G).symm ≪≫
      eqToIso (by rw [hq]) ≪≫ (smallEtalePullbackId Y).app G
  exact (isFiniteLocallyConstant_iso ((smallEtalePullback _).mapIso e)).mp h

end WeilConjectures.TraceFormula.Finiteness
end

end

section

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- On the spectrum of a field, a constructible torsion étale sheaf is finite locally constant -/
theorem _root_.solution {K : Type u} [Field K]
    {F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of K))}
    (hF : IsConstructibleTorsion F) : IsFiniteLocallyConstant F := by
  obtain ⟨S, hS⟩ := exists_stratification_of_isAffine hF
  have hc : (default : Spec (CommRingCat.of K)) ∈ ⋃ j, Set.range (S.map j) := by
    rw [S.iUnion_range]
    trivial
  obtain ⟨j, x, _⟩ := Set.mem_iUnion.mp hc
  have hr : Set.range (S.map j) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨x, Subsingleton.elim _ _⟩
  have : Surjective (S.map j) := ⟨Set.range_eq_univ.mp hr⟩
  have : IsClosedImmersion (S.map j) :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [hr]; exact isClosed_univ)
  have : IsIso (S.map j) := isIso_of_isClosedImmersion_of_surjective _
  have h := isFiniteLocallyConstant_pullback (inv (S.map j)) (hS j)
  let e : (smallEtalePullback (inv (S.map j))).obj
      ((smallEtalePullback (S.map j)).obj F) ≅ F :=
    ((smallEtalePullbackComp _ _).app F).symm ≪≫
      eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ (smallEtalePullbackId _).app F
  exact (isFiniteLocallyConstant_iso e).mp h

end WeilConjectures.CurveTrace
end

end
