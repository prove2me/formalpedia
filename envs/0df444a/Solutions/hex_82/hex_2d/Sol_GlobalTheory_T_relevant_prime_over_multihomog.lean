-- Prove2me | solution 1 for GlobalTheory.T.relevant_prime_over_multihomog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:29.697983+00:00
-- url     : https://prove2.me/submissions/067afe7c-0584-43af-8eae-fe1f61d4dea0

import Mathlib
import Definitions.hex_4f.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RelevantPrimeOverMultihomog
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_10.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RelevantPrimeOverMultihomogStatement
import Theorems.hex_32.hex_fa.Thm_GlobalTheory_CompanionTheory_Ggeo_TorusOrbit_exists_orbit_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MvPolynomial (Σ k, ι k) ℤ)) (z : ((Σ k, ι k) → ℂ)), GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomogIdeal P → z ∈ ReciprocityTheory.ChartRestriction.G.Geo.mcPts P → ∃ W : Ideal (MvPolynomial (Σ k, ι k) ℤ), W.IsPrime ∧ P ≤ W ∧ GroundTheory.Heights₂.Heights.NumbersDVR.IsRelevant W ∧ (∀ p : Nat.Primes, (C ((p : ℕ) : ℤ) : MvPolynomial (Σ k, ι k) ℤ) ∉ W) ∧ ∀ s : MvPolynomial (Σ k, ι k) ℤ, s ∉ W → ∃ a : K → ℕ, eval z (MvPolynomial.map (Int.castRingHom ℂ) (weightedHomogeneousComponent (GroundTheory.Heights₂.Heights.NumbersDVR.blockWeight ι) a s)) ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.TorusOrbit.exists_orbit_prime | exact GlobalTheory.CompanionTheory.Ggeo.TorusOrbit.exists_orbit_prime | (intros; apply GlobalTheory.CompanionTheory.Ggeo.TorusOrbit.exists_orbit_prime <;> assumption)
end _root_.GlobalTheory.T
