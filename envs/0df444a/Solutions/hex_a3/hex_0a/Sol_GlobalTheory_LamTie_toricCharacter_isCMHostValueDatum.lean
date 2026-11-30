-- Prove2me | solution 1 for GlobalTheory.LamTie.toricCharacter_isCMHostValueDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:30:00.576043+00:00
-- url     : https://prove2.me/submissions/82d3f221-ad01-4a69-8b6a-be5fa6eb5943

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_9f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseCondOfSplitPrimesStatement
import Definitions.hex_17.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitsInCMFieldPlaceBelowOfCompletelySplitStatement
import Definitions.hex_e5.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateEmbeddingIsCMTypeSqrtMinusDStatement
import Definitions.hex_9c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0HasInfinityTypeConjRatioStatement
import Definitions.hex_cb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LamConductorExponentStatement
import Definitions.hex_9c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricLam0UnitaryTrivOnMaxRealSubfieldStatement
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricCharacterIsCMHostValueDatum
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_73.hex_f5.Thm_GlobalTheory_T_conjugateEmbedding_isCMType_sqrtMinusD
import Theorems.hex_87.hex_98.Thm_GlobalTheory_T_isBaseCond_of_split_primes
import Theorems.hex_58.hex_03.Thm_GlobalTheory_T_lam0_isUnitary_and_trivOnF
import Theorems.hex_22.hex_39.Thm_GlobalTheory_T_lam_conductor_exponent
import Theorems.hex_98.hex_66.Thm_GlobalTheory_T_one_le_kap_and_lam0_hasInf
import Theorems.hex_62.hex_c0.Thm_GlobalTheory_T_splitsInCMField_placeBelow_of_completelySplit
import Theorems.hex_9f.hex_8a.Thm_GlobalTheory_ToricDenom_over_below


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie
namespace GlobalTheory.LamTie
theorem _root_.solution : ∀ (D : D7) (Z : LamDat D), Z.Ok → ∀ (l : ℕ) (j a : Fin D.R.m) (s : ℕ), 1 ≤ s → (s : ℤ) ≤ (BlochKatoReduction.Gen.NFun D.R : ℤ) + 1 → IsHostDatum D.host (phi D.host) s (Z.kap j a s) (cond0 D.host Z.w0) (Z.lam0 l j a) := by
  intro D Z hZ l j a s hs hN
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  obtain ⟨hcm, hind⟩ := GlobalTheory.T.conjugateEmbedding_isCMType_sqrtMinusD D.R D.host
  obtain ⟨hκ, hinf⟩ := GlobalTheory.T.one_le_kap_and_lam0_hasInf D Z hZ l j a s hN
  obtain ⟨hu, ht⟩ := GlobalTheory.T.lam0_isUnitary_and_trivOnF D Z hZ l j a
  have hb : IsBaseCond (cond0 D.host Z.w0) :=
    GlobalTheory.T.isBaseCond_of_split_primes D.R D.host Z.q0 Z.w0 (fun p hp P hP => by
      obtain ⟨h1, -, h3, h4⟩ := hZ.places.splits p hp
      exact GlobalTheory.T.splitsInCMField_placeBelow_of_completelySplit D.host.E p h1 h3 h4 P hP) hZ.places
  refine ⟨hcm, hind, hs, hκ, hb, hu, ht, hinf, fun v P hP => ⟨fun h => absurd h (Finset.notMem_empty v), fun _ => ?_⟩⟩
  have hv : v = below P := HeightOneSpectrum.ext (hP.symm.trans (over_below P))
  subst hv
  exact GlobalTheory.T.lam_conductor_exponent D Z hZ l j a P
end GlobalTheory.LamTie
