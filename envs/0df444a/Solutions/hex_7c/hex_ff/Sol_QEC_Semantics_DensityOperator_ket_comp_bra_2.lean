-- Prove2me | solution 2 for QEC.Semantics.DensityOperator.ket_comp_bra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:26.069661+00:00
-- url     : https://prove2.me/submissions/c6df9ed6-3928-44e2-97d9-d3c8811e5519

import Definitions.hex_55.hex_cb.Def_QEC_Semantics_Entropy_FiniteDimensional
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder TensorProduct
noncomputable section
open QEC.Semantics.DensityOperator
variable {H : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
omit [FiniteQuantumSystem H]
theorem solution (psi : H) :
    (ket psi).comp (bra psi) = (InnerProductSpace.rankOne Complex psi psi).toLinearMap := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
