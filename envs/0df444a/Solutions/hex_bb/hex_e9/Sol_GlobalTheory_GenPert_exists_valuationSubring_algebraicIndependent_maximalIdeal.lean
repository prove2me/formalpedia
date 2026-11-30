-- Prove2me | solution 1 for GlobalTheory.GenPert.exists_valuationSubring_algebraicIndependent_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:07:17.029593+00:00
-- url     : https://prove2.me/submissions/689a37c7-d632-44b1-9c7d-8d9ffdb51877

import Mathlib
import Definitions.hex_0f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationSubringCentre
import Definitions.hex_74.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationIndependentMaximal
import Theorems.hex_c5.hex_17.Thm_GlobalTheory_LocM_Lift_exists_valuationSubring_centre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GenPert
open MvPolynomial
namespace GlobalTheory.GenPert
theorem _root_.solution :
    ∀ (K : Type) [Field K] (J : Type) [Fintype J], ∃ (Ω : Type) (_ : Field Ω) (R : ValuationSubring Ω)
    (ι : K →+* R) (s : J → R), (∀ j, s j ∈ IsLocalRing.maximalIdeal R) ∧
      (letI : Algebra K Ω := (R.subtype.comp ι).toAlgebra; AlgebraicIndependent K fun j => (s j : Ω)) := by
  intro K _ J _
  have hP : (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial J K →+* K)).IsPrime :=
    RingHom.ker_isPrime _
  obtain ⟨V, ιV, hιV, hmax, -⟩ := GlobalTheory.LocM.Lift.exists_valuationSubring_centre (MvPolynomial J K)
    (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial J K →+* K))
  refine ⟨FractionRing (MvPolynomial J K), inferInstance, V, ιV.comp MvPolynomial.C,
    fun j => ιV (X j), fun j => hmax _ (by simp), ?_⟩
  letI : Algebra K (FractionRing (MvPolynomial J K)) := (V.subtype.comp (ιV.comp C)).toAlgebra
  let f : MvPolynomial J K →ₐ[K] FractionRing (MvPolynomial J K) :=
    { algebraMap (MvPolynomial J K) (FractionRing (MvPolynomial J K)) with
      commutes' := fun r => by
        show algebraMap (MvPolynomial J K) (FractionRing (MvPolynomial J K)) (C r) =
          V.subtype (ιV (C r))
        rw [← hιV]; rfl }
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have h := (MvPolynomial.algebraicIndependent_X J K).map' hf
  convert h using 1
  funext j
  show (V.subtype.comp ιV) (X j) = _
  rw [hιV]; rfl
  all_goals rfl
end GlobalTheory.GenPert
