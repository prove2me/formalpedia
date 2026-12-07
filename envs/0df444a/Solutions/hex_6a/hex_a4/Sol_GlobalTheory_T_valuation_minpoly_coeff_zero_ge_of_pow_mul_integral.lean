-- Prove2me | solution 1 for GlobalTheory.T.valuation_minpoly_coeff_zero_ge_of_pow_mul_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:53:33.668156+00:00
-- url     : https://prove2.me/submissions/a796b309-f7a4-4f72-8fe5-994fb8b87fde

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationMinpolyCoeffZeroGeOfPowMulIntegral
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationMinpolyCoeffZeroGeOfPowMulIntegralStatement
import Theorems.hex_9f.hex_7e.Thm_GlobalTheory_FunObj_SqNum_LowVal_vw_coeff_zero_ge
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial IsDedekindDomain
open Formalism.DivisionValues (vw lw)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ) (β : ℂ) (p : K[X]) (l N : ℕ), GlobalTheory.FunObj.SqNum.IsMinPol σ β p → l.Prime → GlobalTheory.CMVal.IntAt l ((l : ℂ) ^ (N : ℤ) * β) → ∀ w : Formalism.PairingDivisionLocalBalance.Pl K, (l : 𝓞 K) ∈ w.asIdeal → -(((N * p.natDegree : ℕ) : ℤ) * vw w (l : K)) ≤ vw w (p.coeff 0) := by
  first | exact @GlobalTheory.FunObj.SqNum.LowVal.vw_coeff_zero_ge | exact GlobalTheory.FunObj.SqNum.LowVal.vw_coeff_zero_ge | (intros; apply GlobalTheory.FunObj.SqNum.LowVal.vw_coeff_zero_ge <;> assumption)
end _root_.GlobalTheory.T
