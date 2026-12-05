-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_lcc_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T15:01:30.825072+00:00
-- url     : https://prove2.me/submissions/95e4b96f-8044-456f-99a7-e222109ac613

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
import Definitions.hex_a2.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratGeneric
import Theorems.hex_35.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_open_lcc_of_stratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_lcc_basicOpen`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false in

/-- A constructible torsion sheaf on the projective line over a domain is finite locally constant on a basic open of the affine line -/
theorem _root_.solution {A : Type u} [CommRing A] [IsDomain A]
    {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F) :
    ∃ f₀ : A[X], f₀ ≠ 0 ∧ IsFiniteLocallyConstant ((smallEtalePullback
      (Spec.map (CommRingCat.ofHom (algebraMap A[X] (Localization.Away f₀))) ≫ P1.ιU A)).obj F) := by
  let W : (P1 A).affineOpens := ⟨(P1.ιU A).opensRange, isAffineOpen_opensRange _⟩
  obtain ⟨S, hS⟩ := hF W
  let e := (P1.ιU A).isoOpensRange
  have he : e.hom ≫ W.1.ι = P1.ιU A := Scheme.Hom.isoOpensRange_hom_ι _
  have : Nonempty W.1.toScheme := ⟨e.hom (⊥ : PrimeSpectrum A[X])⟩
  have : IsIntegral W.1.toScheme := isIntegral_of_isOpenImmersion e.inv
  obtain ⟨O, ⟨o, ho⟩, hO⟩ := exists_open_lcc_of_stratification S hS

  let O' : Set (PrimeSpectrum A[X]) := e.hom ⁻¹' (O : Set W.1.toScheme)
  have hO' : IsOpen O' := (O.2).preimage e.hom.continuous
  have hx : e.inv o ∈ O' := by
    change e.hom (e.inv o) ∈ (O : Set W.1.toScheme)
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; exact ho
  obtain ⟨_, ⟨f₀, rfl⟩, hxV, hVO⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hO'
  have hf₀ : f₀ ≠ 0 := by
    rintro rfl
    exact hxV (Ideal.zero_mem _)
  refine ⟨f₀, hf₀, ?_⟩
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap A[X] (Localization.Away f₀)))
  have hψ : Set.range (ψ ≫ e.hom) ⊆ Set.range O.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : ψ y ∈ (PrimeSpectrum.basicOpen f₀ : Set (PrimeSpectrum A[X])) := by
      have : ψ y ∈ Set.range (PrimeSpectrum.comap
          (algebraMap A[X] (Localization.Away f₀))) := ⟨y, rfl⟩
      rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away f₀) f₀] at this
    exact hVO hy
  let k := IsOpenImmersion.lift O.ι (ψ ≫ e.hom) hψ
  have hk : k ≫ O.ι = ψ ≫ e.hom := IsOpenImmersion.lift_fac _ _ _
  refine isFiniteLocallyConstant_pullback_of_fac k (O.ι ≫ W.1.ι) ?_
    (isFiniteLocallyConstant_pullback_comp_of O.ι W.1.ι hO)
  rw [← Category.assoc, hk, Category.assoc, he]

end WeilConjectures.TraceFormula.Finiteness
end

end
