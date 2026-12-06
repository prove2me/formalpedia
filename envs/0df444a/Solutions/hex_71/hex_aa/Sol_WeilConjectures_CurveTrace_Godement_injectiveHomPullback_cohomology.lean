-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.injectiveHomPullback_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T16:11:47.635681+00:00
-- url     : https://prove2.me/submissions/f5f7b193-2bca-4fb2-aebf-2493a5bc653e

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_66.hex_91.Def_WeilConjectures_CurveTrace_CocycleFunctorMap
import Definitions.hex_8a.hex_03.Def_WeilConjectures_CurveTrace_CocycleSingleFunctorTerms
import Definitions.hex_48.hex_36.Def_WeilConjectures_CurveTrace_ExactFunctorCocycle
import Definitions.hex_91.hex_a4.Def_WeilConjectures_CurveTrace_ExactMappedCocycleFactors
import Definitions.hex_0b.hex_3d.Def_WeilConjectures_CurveTrace_ExtCocyclePrecomp
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_71.hex_8c.Def_WeilConjectures_CurveTrace_PerfectInjectivePullbackCocycle
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_7c.hex_a9.Thm_WeilConjectures_CurveTrace_Godement_injectiveHomPullback_term
import Theorems.hex_10.hex_90.Thm_WeilConjectures_CurveTrace_cocycleFunctorMap_fromSingleTerm
import Theorems.hex_07.hex_70.Thm_WeilConjectures_CurveTrace_extResolutionCocycle_postcomp
import Theorems.hex_1a.hex_ad.Thm_WeilConjectures_CurveTrace_ext_mapExactFunctor_eq_resolutionCocycle
import Theorems.hex_2d.hex_cb.Thm_WeilConjectures_CurveTrace_homComplexHomologyMap_cocycle

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.injectiveHomPullback_cohomology`

Elementary (Ext groups computed as cohomology of Hom complexes into an injective resolution, and their pullback along an isomorphism of schemes); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open CochainComplex HomComplex WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] pullbackCocyclePreservesInjectives

variable (A : SmallEtaleAbelianSheaf Y) (n : ℕ)
  (x : Cocycle ((singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj
    (const Y (AddCommGrpCat.of (ULift.{1} ℤ)))) (CompactSupportModel.resolution A).cochainComplex n)

theorem etalePullback_extResolutionCocycle :
    (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        (((CompactSupportModel.resolution A).extEquivCohomologyClass.symm (.mk x)).mapExactFunctor
          (smallEtalePullback f)) (zero_add n) =
      (exactMappedInjectiveResolution (smallEtalePullback f) (CompactSupportModel.resolution A)).extEquivCohomologyClass.symm
        (.mk (etalePullbackResolutionCocycle f A n x)) := by
  rw [ext_mapExactFunctor_eq_resolutionCocycle, extResolutionCocycle_precomp]
  rfl

end WeilConjectures.CurveTrace

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open CochainComplex HomComplex WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)
  (q : ℕ) (x : Cocycle ((singleFunctor (SmallEtaleAbelianSheaf Y) 0).obj (integralSheaf Y))
    (CompactSupportModel.resolution A).cochainComplex q)

set_option maxHeartbeats 600000 in
theorem injectiveHomPullback_cocycleImage :
    ((injectiveHomPullback f A).f (q : ℤ)).hom x.1 = (injectiveHomPullbackCocycle f A q x).1 := by
  apply (Cochain.fromSingleEquiv (zero_add (q : ℤ))).injective
  rw [injectiveHomPullback_term, Cochain.fromSingleEquiv_fromSingleMk]
  simp only [injectiveHomPullbackCocycle, etalePullbackResolutionCocycle,
    exactMappedResolutionCocycle_factor]
  rw [cocycleFromSingle_postcompTerm, cocycleFromSingle_precompTerm,
    cocycleFromSingle_postcompTerm]
  simp only [Functor.mapCochainComplexSingleFunctor]
  rw [cocycleFunctorMap_fromSingleTerm]
  simp only [injectivePullbackCoefficientMap, injectiveCoefficientMap, comp_f, Category.assoc]

end WeilConjectures.CurveTrace.Godement

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open CochainComplex HomComplex WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y) (q : ℕ)

/-- The pullback of Hom complexes into injective resolutions induces, on every class, the pullback of Ext classes. -/
theorem _root_.solution
    (v : (CompactSupportModel.globalComplex A).homology (q : ℤ)) :
    CompactSupportModel.globalCohomologyEquiv ((smallEtalePullback f).obj A) q
        (HomologicalComplex.homologyMap (injectiveHomPullback f A) (q : ℤ) v) =
      (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        ((CompactSupportModel.globalCohomologyEquiv A q v).mapExactFunctor
          (smallEtalePullback f)) (zero_add q) := by
  obtain ⟨x, hx⟩ := CohomologyClass.mk_surjective
    (homologyAddEquiv _ _ (q : ℤ) v)
  have hv : v = (homologyAddEquiv _ _ (q : ℤ)).symm (.mk x) := by
    exact ((homologyAddEquiv _ _ (q : ℤ)).injective (by simpa using hx.symm))
  subst v
  have h := homComplexHomologyMap_cocycle (injectiveHomPullback f A) (q : ℤ)
    x (injectiveHomPullbackCocycle f A q x) (injectiveHomPullback_cocycleImage f A q x)
  refine (congrArg
    (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).extAddEquivCohomologyClass.symm h).trans ?_
  have he : CompactSupportModel.globalCohomologyEquiv A q
      ((homologyAddEquiv _ _ (q : ℤ)).symm (.mk x)) =
      (CompactSupportModel.resolution A).extAddEquivCohomologyClass.symm (.mk x) :=
    congrArg (CompactSupportModel.resolution A).extAddEquivCohomologyClass.symm
      ((homologyAddEquiv _ _ (q : ℤ)).apply_symm_apply (.mk x))
  rw [he]
  change (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).extEquivCohomologyClass.symm
      (.mk (injectiveHomPullbackCocycle f A q x)) =
    (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
      (((CompactSupportModel.resolution A).extEquivCohomologyClass.symm (.mk x)).mapExactFunctor
        (smallEtalePullback f)) (zero_add q)
  rw [etalePullback_extResolutionCocycle]
  have hp := extResolutionCocycle_postcomp
    (exactMappedInjectiveResolution (smallEtalePullback f) (CompactSupportModel.resolution A))
    (CompactSupportModel.resolution ((smallEtalePullback f).obj A))
    (injectiveCoefficientHom
      (exactMappedInjectiveResolution (smallEtalePullback f) (CompactSupportModel.resolution A))
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)) (𝟙 _))
    (etalePullbackResolutionCocycle f A q x)
  simpa only [Ext.comp_mk₀_id, injectiveHomPullbackCocycle] using hp.symm

end WeilConjectures.CurveTrace.Godement
