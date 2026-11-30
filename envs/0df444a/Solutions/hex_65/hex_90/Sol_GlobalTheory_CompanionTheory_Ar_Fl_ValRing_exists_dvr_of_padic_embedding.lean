-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.ValRing.exists_dvr_of_padic_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:28.5018+00:00
-- url     : https://prove2.me/submissions/f045de46-aa23-457c-9342-0893511afc41

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_38.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
import Theorems.hex_fe.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ValRing_unitBall_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ValRing
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (j : K →+* ℂ_[p])
namespace GlobalTheory.CompanionTheory.Ar.Fl.ValRing
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (j : K →+* ℂ_[p]), ∃ (V : ValuationSubring K), IsDiscreteValuationRing V ∧
      (∀ a : K, ‖j a‖ ≤ 1 ↔ a ∈ V) ∧ (∀ a : 𝓞 K, (a : K) ∈ V) ∧
      ∀ n : ℕ, ¬ (p : ℕ) ∣ n → ‖j (n : K)‖ = 1 := by
  intro K _ _ p j
  refine ⟨unitBall j, ?_, fun a => Iff.rfl, integer_mem_unitBall j, fun n hn => ?_⟩
  · rw [unitBall_eq]
    infer_instance
  · rw [map_natCast, norm_natCast_padicComplex, Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd p.2).2 hn
end GlobalTheory.CompanionTheory.Ar.Fl.ValRing
