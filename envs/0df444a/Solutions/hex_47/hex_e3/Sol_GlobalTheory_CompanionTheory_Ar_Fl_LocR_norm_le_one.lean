-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.LocR.norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:24:32.781063+00:00
-- url     : https://prove2.me/submissions/32870f12-fd2f-4f91-855d-ea30a29e3821

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_dd.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizableStatement
import Definitions.hex_db.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsRealDifferentGeneratorStatement
import Definitions.hex_cd.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIntegralIffDenominatorStatement
import Definitions.hex_83.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsNotMemSubConjStatement
import Definitions.hex_e5.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDeterminantLogDifferentStatement
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_2c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDeterminantBound
import Theorems.hex_89.hex_e2.Thm_GlobalTheory_CompanionTheory_Relay_padic_integral_iff_denominator
import Theorems.hex_f3.hex_2f.Thm_GlobalTheory_T_padic_integral_iff_denominator
import Theorems.hex_24.hex_62.Thm_PositivityTheory_Xgf_padic_integral_iff_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LocR
open NumberField
variable (E : Type) [Field E] [NumberField E]
variable {E}
variable (E)
variable {E}
namespace GlobalTheory.CompanionTheory.Ar.Fl.LocR
theorem _root_.solution {ℓ : Nat.Primes} (x : locRing E ℓ) (j : E →+* ℂ_[ℓ]) : ‖j (x : E)‖ ≤ 1 :=
  (GlobalTheory.T.padic_integral_iff_denominator E ℓ (x : E)).2 x.2 j
end GlobalTheory.CompanionTheory.Ar.Fl.LocR
