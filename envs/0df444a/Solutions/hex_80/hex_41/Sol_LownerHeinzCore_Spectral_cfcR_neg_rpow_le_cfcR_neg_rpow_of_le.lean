-- Prove2me | solution 1 for LownerHeinzCore.Spectral.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:47:14.280187+00:00
-- url     : https://prove2.me/submissions/03af5aa1-1258-473f-806d-568e08cb8d63

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_2f.hex_58.Thm_LownerHeinzCore_Spectral_power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi
import Theorems.hex_47.hex_c4.Thm_LownerHeinzCore_power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi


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
theorem _root_.solution {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ -(x ^ p)) B ≤ cfcR (fun x : ℝ ↦ -(x ^ p)) A :=
  power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi p hp hA hB hBA hspA hspB
end LownerHeinzCore.Spectral
