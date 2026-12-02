-- Prove2me | solution 1 for UpperTheory.leafLocalization_of_injective_slice_of_restriction_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:43:09.907553+00:00
-- url     : https://prove2.me/submissions/5897e26e-708f-45be-a84c-1eb53fbc3877

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_73.hex_7b.Def_Development_EtaleCohomology_WeilConjectures_AcycPf
import Definitions.hex_25.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPf
import Definitions.hex_7c.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicFreePullbackYonedaOfInjectiveRestricti
import Definitions.hex_ac.hex_45.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NonemptyIsoRelativeEtaleFamilyBaseChange
import Definitions.hex_6e.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicOfIsoOfIsZeroOfBiproduct
import Definitions.hex_3e.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicMappingConeChainsOfHomAcyclicFree
import Definitions.hex_9e.hex_23.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomPresheafIsSheafInjectiveOfHomAcyclic
import Definitions.hex_9b.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalHomComplexIsKInjectiveOfBoundedInjective
import Definitions.hex_e8.hex_95.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCohomologyClassToDerivedHomBijectiveOfKInj
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_c6.hex_15.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LeafLocalizationOfInjectiveSliceOfRestrictionInj
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_T_chosenInjectiveResolution_etaleSheaf_properties
import Theorems.hex_0d.hex_e7.Thm_UpperTheory_exists_cohomologyClass_to_derivedHom_bijective_of_kInjective
import Theorems.hex_23.hex_c8.Thm_UpperTheory_homAcyclic_free_pullback_yoneda_of_injective_restriction
import Theorems.hex_b8.hex_98.Thm_UpperTheory_homAcyclic_mappingCone_chains_of_homAcyclic_free
import Theorems.hex_7e.hex_95.Thm_UpperTheory_homAcyclic_of_iso_of_isZero_of_biproduct
import Theorems.hex_ac.hex_7d.Thm_UpperTheory_nonempty_iso_relativeEtaleFamily_baseChange
import Theorems.hex_7b.hex_2a.Thm_UpperTheory_totalHomComplex_isKInjective_of_bounded_injective
import Theorems.hex_7c.hex_64.Thm_UpperTheory_totalHomPresheaf_isSheaf_injective_of_homAcyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
noncomputable section
namespace UpperTheory
theorem _root_.solution :
    LateralTheory.KummerTheory.InjSlice → LateralTheory.EWeil.AcycPf.RestrInj → LateralTheory.E.LeafConsPf.LeafLoc := by
  intro hS hR q _ i B W Y0 Y1 Y2 ι _ p g1 g2
  obtain ⟨-, hinj, hGE, -⟩ := GlobalTheory.T.chosenInjectiveResolution_etaleSheaf_properties (ZMod q) (tw q i)
  have key : ∀ {G₁ G₂ : B.Etale ⥤ Scheme.{0}} (F : G₁ ⟶ G₂), Good (G₁ ⋙ yoneda ⋙ free (ZMod q)) →
      Good (G₂ ⋙ yoneda ⋙ free (ZMod q)) →
      ∃ h, (TC (coneF F q) (res (ZMod q) (tw q i)) h).IsKInjective := by
    intro G₁ G₂ F h₁ h₂
    obtain ⟨a, b⟩ := UpperTheory.homAcyclic_mappingCone_chains_of_homAcyclic_free q F h₁ h₂
    have c := UpperTheory.totalHomPresheaf_isSheaf_injective_of_homAcyclic q (coneF F q) (res (ZMod q) (tw q i)) a hinj
    choose h hi using c
    refine ⟨h, UpperTheory.totalHomComplex_isKInjective_of_bounded_injective q _ _ h hi b fun n hn => ?_⟩
    exact (res (ZMod q) (tw q i)).isZero_of_isStrictlyGE 0 n hn
  have gy : ∀ {Y : Scheme.{0}} (P : Y ⟶ B), Good (gY P ⋙ yoneda ⋙ free (ZMod q)) :=
    fun P => UpperTheory.homAcyclic_free_pullback_yoneda_of_injective_restriction hS hR q P
  have tr : ∀ {G G' : B.Etale ⥤ Scheme.{0}}, Nonempty (G ≅ G') → Good (G' ⋙ yoneda ⋙ free (ZMod q)) →
      Good (G ⋙ yoneda ⋙ free (ZMod q)) := by
    rintro G G' ⟨e⟩ h
    exact (UpperTheory.homAcyclic_of_iso_of_isZero_of_biproduct q B).1 _ _ ⟨Functor.isoWhiskerRight e.symm _⟩ h
  have gyw : ∀ {Y : Scheme.{0}} (P : Y ⟶ B), Good (gYW P ι ⋙ yoneda ⋙ free (ZMod q)) :=
    fun P => tr (UpperTheory.nonempty_iso_relativeEtaleFamily_baseChange P ι).1 (gy _)
  have gb : Good (gB B ⋙ yoneda ⋙ free (ZMod q)) := tr (UpperTheory.nonempty_iso_relativeEtaleFamily_baseChange p ι).2.1 (gy _)
  have gbw : Good (gBW ι ⋙ yoneda ⋙ free (ZMod q)) := tr (UpperTheory.nonempty_iso_relativeEtaleFamily_baseChange p ι).2.2 (gy _)
  obtain ⟨h0, k0⟩ := key (fY p ι) (gyw _) (gy _)
  obtain ⟨h1, k1⟩ := key (fY (g1 ≫ p) ι) (gyw _) (gy _)
  obtain ⟨h2, k2⟩ := key (fY (g2 ≫ g1 ≫ p) ι) (gyw _) (gy _)
  obtain ⟨hL, kL⟩ := key (fB ι) gbw gb
  obtain ⟨l, lb, ln, lm⟩ := UpperTheory.exists_cohomologyClass_to_derivedHom_bijective_of_kInjective q B (res (ZMod q) (tw q i))
  have w1 : fY (g1 ≫ p) ι ≫ mYn p g1 = mWn p g1 ι ≫ fY p ι :=
    NatTrans.ext (funext fun U => (pullback.lift_fst _ _ _).symm)
  have w2 : fY (g2 ≫ g1 ≫ p) ι ≫ mYn (g1 ≫ p) g2 = mWn (g1 ≫ p) g2 ι ≫ fY (g1 ≫ p) ι :=
    NatTrans.ext (funext fun U => (pullback.lift_fst _ _ _).symm)
  have w3 : fY (g2 ≫ g1 ≫ p) ι ≫ bY (g2 ≫ g1 ≫ p) = bW (g2 ≫ g1 ≫ p) ι ≫ fB ι :=
    NatTrans.ext (funext fun U => (pullback.lift_fst _ _ _).symm)
  refine ⟨DerivedCategory.Q.obj (TC _ _ h0), DerivedCategory.Q.obj (TC _ _ h1), DerivedCategory.Q.obj (TC _ _ h2),
    DerivedCategory.Q.obj (TC _ _ hL),
    DerivedCategory.Q.map (TM (coneM _ _ w1 q) _ h0 h1), DerivedCategory.Q.map (TM (coneM _ _ w2 q) _ h1 h2),
    DerivedCategory.Q.map (TM (coneM _ _ w3 q) _ hL h2),
    fun U n => l _ h0 U n, fun U n => l _ h1 U n, fun U n => l _ h2 U n, fun U n => l _ hL U n,
    ⟨fun U n => (lb _ h0 k0 U n), fun U U' a n y => ln _ h0 U U' a n y⟩,
    ⟨fun U n => (lb _ h1 k1 U n), fun U U' a n y => ln _ h1 U U' a n y⟩,
    ⟨fun U n => (lb _ h2 k2 U n), fun U U' a n y => ln _ h2 U U' a n y⟩,
    ⟨fun U n => (lb _ hL kL U n), fun U U' a n y => ln _ hL U U' a n y⟩,
    fun U n y => lm _ _ h0 h1 (coneM _ _ w1 q) U n y,
    fun U n y => lm _ _ h1 h2 (coneM _ _ w2 q) U n y,
    fun U n y => lm _ _ hL h2 (coneM _ _ w3 q) U n y⟩
end UpperTheory
