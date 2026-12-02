-- Prove2me | solution 1 for LownerHeinzCore.cfcR_rpow_le_cfcR_rpow_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:43:24.048678+00:00
-- url     : https://prove2.me/submissions/aee57978-8cee-422a-a4cb-5addecc19195

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Theorems.hex_07.hex_96.Thm_LownerHeinzCore_power_Icc_zero_one_operatorMonotoneOn_Ici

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
theorem _root_.solution {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x ^ p) B ≤ cfcR (fun x : ℝ ↦ x ^ p) A :=
  power_Icc_zero_one_operatorMonotoneOn_Ici p hp hA hB hBA hspA hspB
end LownerHeinzCore
