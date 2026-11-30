-- Prove2me | solution 1 for QEC.Semantics.ThermalEncoding.PauliLikePair.thermalReferenceState_toOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:23:26.482891+00:00
-- url     : https://prove2.me/submissions/978a36ac-a072-45f2-94f4-788f6c8fa599

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open QEC.Semantics.ThermalEncoding
open Classical
open scoped BigOperators ComplexOrder TensorProduct
variable {H : Type}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
open QEC.Semantics.ThermalEncoding.PauliLikePair
variable (P : PauliLikePair H)
namespace QEC.Semantics.ThermalEncoding.PauliLikePair
theorem _root_.solution
    (sigma : DensityOperator P.AuxiliarySpace) :
    (P.thermalReferenceState sigma).toOperator =
      P.factorization.conjOperator
        (TensorProduct.map ((2 : Complex)⁻¹ • (1 : Operator Qubit.QubitSpace))
          sigma.toOperator) := by
  rfl
end QEC.Semantics.ThermalEncoding.PauliLikePair
