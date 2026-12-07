-- Prove2me | solution 1 for GlobalTheory.RegGenSmooth.smooth_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:42:39.30402+00:00
-- url     : https://prove2.me/submissions/ef0959f5-b9c9-4fd9-a53d-13d0c673d2c9

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_3f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGenericFibreOfAffineOpens
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegGenSmooth
namespace GlobalTheory.RegGenSmooth
theorem _root_.solution (K : Type) [Field K] [PerfectField K] (B : Type) [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (d : ℕ)
    (h : ∀ (m : Ideal B) [m.IsMaximal], IsRegularLocalRing (Localization.AtPrime m) ∧
      ringKrullDim (Localization.AtPrime m) = d) :
    SmoothOfRelativeDimension d (spMap (algebraMap K B)) := by
  have : Algebra.FinitePresentation K B := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have key (m : Ideal B) (hm : m.IsMaximal) :
      ∃ f ∉ m, Algebra.IsStandardSmoothOfRelativeDimension d K (Localization.Away f) := by
    obtain ⟨h₁, h₂⟩ := h m
    have h₃ := formallySmooth_of_isRegularLocalRing_of_perfectField K (Localization.AtPrime m)
    have := formallyEtale_residueField_of_isMaximal K K m (Localization.AtPrime m)
    obtain ⟨-, h₄⟩ := free_and_finrank_kaehler_eq_finrank_cotangentSpace K (Localization.AtPrime m)
    have h₅ := (IsRegularLocalRing.iff_finrank_cotangentSpace (Localization.AtPrime m)).1 h₁
    rw [h₂, ← h₄] at h₅
    have : Algebra.IsSmoothAt K m := h₃
    exact exists_isStandardSmoothOfRelativeDimension_of_isSmoothAt K m (by exact_mod_cast h₅)
  refine (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mpr ?_
  refine ⟨{f | Algebra.IsStandardSmoothOfRelativeDimension d K (Localization.Away f)}, ?_, ?_⟩
  · by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hs⟩ := key m hm
    exact hf (hle (Ideal.subset_span hs))
  · intro f hf
    have := (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr hf
    rwa [IsScalarTower.algebraMap_eq K B] at this
end GlobalTheory.RegGenSmooth
