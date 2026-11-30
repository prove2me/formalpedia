-- Prove2me | solution 1 for GlobalTheory.ThetaPar.tors_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:50:49.313762+00:00
-- url     : https://prove2.me/submissions/159b7ca5-a229-4e3f-8cb9-bb87debc7cff

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodicStatement
import Definitions.hex_73.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormTangentDenominatorEqOneOfUnitDiscrDoubleStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameterStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifferenceStatement
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelTangentLawAtDoubleStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaAddMulSubAtZeroStatement
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOtherHalfPeriodStatement
import Definitions.hex_f8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateLogNormParallelogramLaw
import Theorems.hex_16.hex_35.Thm_GlobalTheory_ThetaPar_natmul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar
open GlobalTheory.EvenTheta GlobalTheory.ThetaTransl
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ThetaPar
theorem _root_.solution {Λ : AddSubgroup ℂ} {s t : ℂ} (hs : ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ (n : ℂ) * s ∈ Λ)
    (ht : ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ (n : ℂ) * t ∈ Λ) :
    ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ (n : ℂ) * (s + t) ∈ Λ := by
  obtain ⟨n, hn, hnp, hs⟩ := hs
  obtain ⟨k, hk, hkp, ht⟩ := ht
  refine ⟨n * k, Nat.mul_pos hn hk, Nat.coprime_mul_iff_left.2 ⟨hnp, hkp⟩, ?_⟩
  have e : ((n * k : ℕ) : ℂ) * (s + t) = (k : ℂ) * ((n : ℂ) * s) + (n : ℂ) * ((k : ℂ) * t) := by
    push_cast; ring
  rw [e]
  exact add_mem (natmul_mem hs k) (natmul_mem ht n)
end GlobalTheory.ThetaPar
