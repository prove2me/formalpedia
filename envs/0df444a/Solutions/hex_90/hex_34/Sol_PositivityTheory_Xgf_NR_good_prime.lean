-- Prove2me | solution 1 for PositivityTheory.Xgf.NR.good_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:32.271801+00:00
-- url     : https://prove2.me/submissions/4735253e-ed9f-4561-9fb2-df161edd8541

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
import Theorems.hex_3b.hex_da.Thm_PositivityTheory_Xgf_NR_norm_padicNat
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
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NR
namespace PositivityTheory.Xgf.NR
theorem _root_.solution (q : ℕ) (hq : q.Prime) : Good q := by
  unfold Good
  simp only [Rat.cast_natCast]
  have e : ∀ p : Nat.Primes, Real.log ‖(q : ℂ_[p])‖ = if (p : ℕ) = q then -Real.log q else 0 := by
    intro p
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    rw [norm_padicNat]
    split_ifs with h
    · subst h
      rw [padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast, Real.log_inv]
    · haveI : Fact q.Prime := ⟨hq⟩
      rw [padicNorm.padicNorm_of_prime_of_ne h, Rat.cast_one, Real.log_one]
  refine ⟨(Set.finite_singleton (⟨q, hq⟩ : Nat.Primes)).subset ?_, ?_⟩
  · intro (p : Nat.Primes) hp
    have hp' := hp
    simp only [Set.mem_setOf_eq, e] at hp'
    have h2 : (if (p : ℕ) = q then -Real.log q else 0) ≠ 0 := hp'
    by_cases h : (p : ℕ) = q
    · exact Set.mem_singleton_iff.2 (Subtype.ext h)
    · exact absurd (if_neg h) h2
  · rw [finsum_congr e, finsum_eq_single (fun x : Nat.Primes => if (x : ℕ) = q then -Real.log q else 0) ⟨q, hq⟩
      (fun p hp => if_neg fun h => hp (Subtype.ext h))]
    simp
end PositivityTheory.Xgf.NR
