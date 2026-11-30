-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:31.375588+00:00
-- url     : https://prove2.me/submissions/21847f59-e9ea-4be8-8941-78903ec02df9

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence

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
theorem _root_.solution (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I ≠ 0) {l : ℕ} (hl : l.Prime)
    (hd : l ∣ Ideal.absNorm I) : ∃ x : 𝓞 K ⧸ I, x ≠ 0 ∧ (l : 𝓞 K ⧸ I) * x = 0 := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hI hd
  haveI := Nat.finite_of_card_ne_zero hI
  haveI := Fact.mk hl
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' l hd
  refine ⟨x, fun h => ?_, ?_⟩
  · rw [h, addOrderOf_zero] at hx; exact hl.one_lt.ne hx
  · rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
end GlobalTheory.CompanionTheory.Ar.Br.Dd
