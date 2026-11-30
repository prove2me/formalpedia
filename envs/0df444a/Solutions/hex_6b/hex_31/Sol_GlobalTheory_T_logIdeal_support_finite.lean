-- Prove2me | solution 1 for GlobalTheory.T.logIdeal_support_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:21.797933+00:00
-- url     : https://prove2.me/submissions/2fd6e75b-0250-436a-8ace-267eb49aa832

import Mathlib
import Definitions.hex_2d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFinite
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_a6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFiniteStatement
import Theorems.hex_52.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Fl_finite_logIdeal_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (I : Ideal (𝓞 E)), I ≠ ⊥ → {p : Nat.Primes | ∃ j : 𝓞 E →+* ℂ_[p], logIdeal j I ≠ 0}.Finite := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fl.finite_logIdeal_ne_zero | exact GlobalTheory.CompanionTheory.Ar.Fl.finite_logIdeal_ne_zero | (intros; apply GlobalTheory.CompanionTheory.Ar.Fl.finite_logIdeal_ne_zero <;> assumption)
end _root_.GlobalTheory.T
