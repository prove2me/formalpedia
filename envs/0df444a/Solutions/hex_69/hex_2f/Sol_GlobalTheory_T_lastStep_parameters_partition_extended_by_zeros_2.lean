-- Prove2me | solution 2 for GlobalTheory.T.lastStep_parameters_partition_extended_by_zeros
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:46:57.721837+00:00
-- url     : https://prove2.me/submissions/77669795-3946-4e8a-a596-ba8625b1447a

import Mathlib
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_24.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZerosStatement
import Theorems.hex_aa.hex_de.Thm_GlobalTheory_LastStepParam_lastStep_param


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Fin D.R.m) (τ : D.what₂.Tau) (n N : ℕ) (lam : Fin n → ℝ) (ε : Fin n → Bool) (lam' : Fin N → ℝ) (ε' : Fin N → Bool), (k : ℕ) + 1 = D.R.m → n = D.R.r + k * D.R.t → N = n + D.R.t → IsEnum (parB (Ptw D) k τ) lam ε → IsEnum (parB (Ptw D) D.R.m τ) lam' ε' → ε = allPos n ∧ ε' = allPos N ∧ ∃ x₁ x₃ : ℤ, (x₁ : ℚ) = expS D k τ + (n : ℚ) / 2 ∧ (x₃ : ℚ) = -((N : ℚ) / 2 + expT D k τ) ∧ ∃ (hn : n ≤ N) (ν : Fin N → ℕ), Antitone ν ∧ (∀ b : Fin N, n ≤ (b : ℕ) → ν b = 0) ∧ (∀ a, Formalism.QuantumDeterminants.lowK (allPos n) lam a = (x₃ : ℝ) - ν (Fin.castLE hn (Fin.rev a))) ∧ ∀ b, Formalism.QuantumDeterminants.lowK (allPos N) lam' b = -(x₁ : ℝ) - ν (Fin.rev b) := by
  first | exact @GlobalTheory.LastStepParam.lastStep_param | exact GlobalTheory.LastStepParam.lastStep_param | (intros; apply GlobalTheory.LastStepParam.lastStep_param <;> assumption)
end _root_.GlobalTheory.T
