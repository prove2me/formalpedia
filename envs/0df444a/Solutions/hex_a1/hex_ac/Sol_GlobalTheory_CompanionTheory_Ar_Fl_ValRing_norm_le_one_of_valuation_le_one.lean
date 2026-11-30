-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.ValRing.norm_le_one_of_valuation_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:03:05.835991+00:00
-- url     : https://prove2.me/submissions/8c35d1ac-0504-45d4-9c02-d1c7a6a79051

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_38.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ValRing
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (j : K →+* ℂ_[p])
namespace GlobalTheory.CompanionTheory.Ar.Fl.ValRing
theorem _root_.solution {y : K} (hy : (place j).valuation K y ≤ 1) :
    ‖j y‖ ≤ 1 := by
  obtain ⟨n, d, h⟩ := (place j).exists_primeCompl_mul_eq_of_integer y hy
  have hd : ‖j ((d : 𝓞 K) : K)‖ = 1 :=
    le_antisymm (norm_integer_le_one j _) (not_lt.1 d.2)
  have h2 := congrArg (fun t => ‖j t‖) h
  simp only [map_mul, norm_mul] at h2
  change ‖j y‖ * ‖j ((d : 𝓞 K) : K)‖ = ‖j (n : K)‖ at h2
  rw [hd, mul_one] at h2
  exact h2.le.trans (norm_integer_le_one j n)
end GlobalTheory.CompanionTheory.Ar.Fl.ValRing
