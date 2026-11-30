-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.norm_absNorm_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:53:30.710843+00:00
-- url     : https://prove2.me/submissions/14267795-0526-40b0-b4bc-5a1f76007b98

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_1b.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_absNorm_eq_pow
import Theorems.hex_a3.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_norm_natCast_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K)) (hp : ((p : ℕ) : 𝓞 K) ∈ la.asIdeal) :
    ‖((Ideal.absNorm la.asIdeal : ℕ) : ℂ_[p])‖ = ((Ideal.absNorm la.asIdeal : ℕ) : ℝ)⁻¹ := by
  rw [absNorm_eq_pow la hp, Nat.cast_pow, Nat.cast_pow, norm_pow, norm_natCast_p, inv_pow]
end GlobalTheory.CompanionTheory.Ar.Br.Dd
