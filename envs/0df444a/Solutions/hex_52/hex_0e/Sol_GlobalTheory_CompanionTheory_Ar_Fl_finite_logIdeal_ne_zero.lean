-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.finite_logIdeal_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:46.11296+00:00
-- url     : https://prove2.me/submissions/4b535b68-61a8-439f-9b9e-54fb5110a337

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Definitions.hex_2d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealSupportFinite
import Theorems.hex_e3.hex_d0.Thm_PositivityTheory_Xgf_logIdeal_support_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
namespace GlobalTheory.CompanionTheory.Ar.Fl
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (I : Ideal (𝓞 E)), I ≠ ⊥ →
    {p : Nat.Primes | ∃ j : 𝓞 E →+* ℂ_[p], logIdeal j I ≠ 0}.Finite :=
  @PositivityTheory.Xgf.logIdeal_support_finite
end GlobalTheory.CompanionTheory.Ar.Fl
