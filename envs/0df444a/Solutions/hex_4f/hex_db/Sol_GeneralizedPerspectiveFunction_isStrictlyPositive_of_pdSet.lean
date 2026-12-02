-- Prove2me | solution 1 for GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:55:56.144308+00:00
-- url     : https://prove2.me/submissions/a7b349fa-a3c1-4601-b1eb-0096f97e94fe

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate

set_option autoImplicit true
open GeneralizedPerspectiveFunction
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace GeneralizedPerspectiveFunction
theorem _root_.solution {σ : B ℋ} (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    IsStrictlyPositive σ := (pdSet_membership_certificate σ).1 hσ
end GeneralizedPerspectiveFunction
