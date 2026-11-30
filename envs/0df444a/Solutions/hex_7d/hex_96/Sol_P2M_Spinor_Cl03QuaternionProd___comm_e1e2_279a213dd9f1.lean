-- Prove2me | solution 1 for P2M_Spinor_Cl03QuaternionProd___comm_e1e2_279a213dd9f1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:01:18.23517+00:00
-- url     : https://prove2.me/submissions/db73e34e-3241-41fe-826f-89e3063d5bf1

import Definitions.hex_80.hex_38.Def_Spinor_LowDimensional
import Mathlib.Algebra.QuaternionBasis
import Definitions.hex_e6.hex_8e.Def_Spinor_Cl03QuaternionProd

set_option autoImplicit false
open Spinor
open Spinor.Cl03QuaternionProd
noncomputable section
open scoped Quaternion
open CliffordAlgebra
local notation "H" => ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]
namespace Spinor.Cl03QuaternionProd
theorem _root_.solution : ω * (e1 * e2) = (e1 * e2) * ω := by
  rw [← mul_assoc, ω_comm_e1, mul_assoc, ω_comm_e2, ← mul_assoc]
end Spinor.Cl03QuaternionProd
