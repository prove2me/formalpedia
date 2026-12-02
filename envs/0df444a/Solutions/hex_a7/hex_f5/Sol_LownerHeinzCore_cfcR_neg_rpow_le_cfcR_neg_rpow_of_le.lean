-- Prove2me | solution 1 for LownerHeinzCore.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:02.464164+00:00
-- url     : https://prove2.me/submissions/807a911b-7914-41b3-a044-18b8187c3ce8

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Theorems.hex_47.hex_c4.Thm_LownerHeinzCore_power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐]
namespace LownerHeinzCore
theorem _root_.solution {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ -(x ^ p)) B ≤ cfcR (fun x : ℝ ↦ -(x ^ p)) A :=
  power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi p hp hA hB hBA hspA hspB
end LownerHeinzCore
