-- Prove2me | solution 1 for GlobalTheory.T.theta_distribution_heisenberg_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:36.331646+00:00
-- url     : https://prove2.me/submissions/083c46f0-5ee5-4394-977e-36e0ebf3bf7c

import Mathlib
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompanionTheory_AdelicHeis_schr_mem_and_thetaSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ : Type) [Fintype κ] (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ), Continuous ψ → ψ ≠ 1 → (∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) → (∀ w, ∀ Φ ∈ schA F κ, schr ψ w Φ ∈ schA F κ) ∧ ∀ (w : (κ → F) × (κ → F)) (Φ : (κ → AdeleRing (𝓞 F) F) → ℂ), thetaSum F (schr ψ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (w.1 i), fun i => algebraMap F (AdeleRing (𝓞 F) F) (w.2 i)) Φ) = thetaSum F Φ := by
  first | exact @GlobalTheory.CompanionTheory.AdelicHeis.schr_mem_and_thetaSum | exact GlobalTheory.CompanionTheory.AdelicHeis.schr_mem_and_thetaSum | (intros; apply GlobalTheory.CompanionTheory.AdelicHeis.schr_mem_and_thetaSum <;> assumption)
end _root_.GlobalTheory.T
