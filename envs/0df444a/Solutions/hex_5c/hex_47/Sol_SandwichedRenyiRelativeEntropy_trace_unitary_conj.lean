-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.trace_unitary_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:29:39.555948+00:00
-- url     : https://prove2.me/submissions/a4e05df9-be3c-49fa-b721-08dcc1ef6c56

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Theorems.hex_6b.hex_19.Thm_SandwichedRenyiRelativeEntropy_trace_mul_comm


set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (A : L ℋ) (U : unitary (L ℋ)) :
    Tr ((U : L ℋ) * A * (star U : L ℋ)) = Tr A := by
  calc
    Tr ((U : L ℋ) * A * (star U : L ℋ)) =
        Tr ((star U : L ℋ) * ((U : L ℋ) * A)) := LinearMap.trace_mul_comm (R := ℂ) (M := ℋ) _ _
    _ = Tr A := by
      rw [← mul_assoc, (Unitary.mem_iff.mp U.property).1, one_mul]
end SandwichedRenyiRelativeEntropy
