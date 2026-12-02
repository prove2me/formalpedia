-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tensorMap_right_unitary_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:32:41.226337+00:00
-- url     : https://prove2.me/submissions/1b286d22-0e94-4d1d-a32d-c6733c7c3ca6

import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_8d.hex_58.Def_Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Theorems.hex_0c.hex_ab.Thm_TensorCFC_tensorMap_right_star


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁] [Nontrivial ℋ₂]
    (u : unitary (L ℋ₂)) :
    TensorProduct.map (LinearMap.id (M := ℋ₁)) ((u : L ℋ₂)) ∈
      unitary (L (ℋ₁ ⊗[ℂ] ℋ₂)) := by
  have h_id_mul_id : (LinearMap.id : L ℋ₁) * LinearMap.id = 1 := mul_one _
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [TensorCFC.tensorMap_right_star, ← TensorProduct.map_mul, h_id_mul_id,
        (Unitary.mem_iff.mp u.property).1]
    exact TensorProduct.map_one
  · rw [TensorCFC.tensorMap_right_star, ← TensorProduct.map_mul, h_id_mul_id,
        (Unitary.mem_iff.mp u.property).2]
    exact TensorProduct.map_one
end SandwichedRenyiRelativeEntropy
