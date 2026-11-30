-- Prove2me | solution 1 for GlobalTheory.OrderNorm.local_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:25:40.558321+00:00
-- url     : https://prove2.me/submissions/df0c3d30-e44b-4fc5-b8cc-5c5f9c629084

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Theorems.hex_5d.hex_11.Thm_GlobalTheory_OrderNorm_length_quot_ringEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm
namespace GlobalTheory.OrderNorm
theorem _root_.solution {R : Type*} [CommRing R] (M : Submonoid R) (B : Type*) [CommRing B]
    [Algebra R B] [IsLocalization M B] (n : Ideal B) [n.IsPrime] (T : Type*) [CommRing T]
    [IsLocalRing T] [Algebra R T] [IsLocalization.AtPrime T (n.comap (algebraMap R B))] (t : R) :
    Module.length T (T ⧸ Ideal.span {algebraMap R T t}) =
      Module.length (Localization.AtPrime n) (Localization.AtPrime n ⧸
        Ideal.span {algebraMap B (Localization.AtPrime n) (algebraMap R B t)}) ∧
    Nat.card (ResidueField T) = Nat.card (ResidueField (Localization.AtPrime n)) := by
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime n) n
  let e : T ≃ₐ[R] Localization.AtPrime n :=
    IsLocalization.algEquiv (n.comap (algebraMap R B)).primeCompl T (Localization.AtPrime n)
  have he : e.toRingEquiv (algebraMap R T t) =
      algebraMap B (Localization.AtPrime n) (algebraMap R B t) := by
    change e (algebraMap R T t) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply R B (Localization.AtPrime n)]
  refine ⟨?_, ?_⟩
  · have h := length_quot_ringEquiv e.toRingEquiv (algebraMap R T t)
    rw [he] at h
    exact h
  · exact Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).toEquiv
end GlobalTheory.OrderNorm
