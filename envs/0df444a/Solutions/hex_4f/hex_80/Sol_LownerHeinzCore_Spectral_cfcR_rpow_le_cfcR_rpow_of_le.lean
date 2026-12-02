-- Prove2me | solution 1 for LownerHeinzCore.Spectral.cfcR_rpow_le_cfcR_rpow_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:46:00.159174+00:00
-- url     : https://prove2.me/submissions/98e3e650-6cbf-4367-abe9-db8ac7d428f2

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_a4.hex_20.Thm_LownerHeinzCore_Spectral_power_Icc_zero_one_operatorMonotoneOn_Ici
import Theorems.hex_07.hex_96.Thm_LownerHeinzCore_power_Icc_zero_one_operatorMonotoneOn_Ici


set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
omit [Nontrivial 𝓐]
namespace LownerHeinzCore.Spectral
theorem _root_.solution {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x ^ p) B ≤ cfcR (fun x : ℝ ↦ x ^ p) A :=
  power_Icc_zero_one_operatorMonotoneOn_Ici p hp hA hB hBA hspA hspB
end LownerHeinzCore.Spectral
