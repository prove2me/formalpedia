-- Prove2me | solution 3 for QEC.Semantics.DensityOperator.ket_comp_bra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:05.993724+00:00
-- url     : https://prove2.me/submissions/e6a7814e-3a58-4213-bb94-7e18d3158668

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ket; try unfold psi; try unfold comp; first | rfl | ring | abel | norm_num | simp_all | grind)
