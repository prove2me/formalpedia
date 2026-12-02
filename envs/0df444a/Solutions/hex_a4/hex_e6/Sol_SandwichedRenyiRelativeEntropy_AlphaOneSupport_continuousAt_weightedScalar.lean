-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuousAt_weightedScalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:50:15.952167+00:00
-- url     : https://prove2.me/submissions/c5f2d49e-99c7-4ef6-85c3-a88c4bb77684

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => weightedScalar q.1 q.2) p := by
  have hr : ContinuousAt (fun q : ℝ × ℝ => |q.2| ^ q.1) p :=
    continuousAt_snd.abs.rpow continuousAt_fst (Or.inr hp)
  exact (Real.continuous_mul_log.continuousAt.comp hr).div continuousAt_fst (ne_of_gt hp)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
