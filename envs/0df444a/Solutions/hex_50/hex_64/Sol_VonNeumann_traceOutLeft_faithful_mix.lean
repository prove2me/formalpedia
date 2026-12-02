-- Prove2me | solution 1 for VonNeumann.traceOutLeft_faithful_mix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:53:06.112963+00:00
-- url     : https://prove2.me/submissions/6c89ea57-4f64-442f-9dda-b5b2c4ca55c4

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Theorems.hex_1e.hex_fe.Thm_VonNeumann_traceOutLeft_map


set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
namespace VonNeumann
theorem _root_.solution
    (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (c lam : ℝ) :
    QuantumChannel.traceOutLeft
        (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1) =
      ((1 - lam : ℝ) : ℂ) • QuantumChannel.traceOutLeft ρ +
        ((lam * (c * (Module.finrank ℂ ℋ₁ : ℝ)) : ℝ) : ℂ) • 1 := by
  rw [map_add, map_smul, map_smul, ← TensorProduct.map_one,
    traceOutLeft_map, LinearMap.trace_one, smul_smul]
  congr 1
  push_cast
  ring_nf
end VonNeumann
