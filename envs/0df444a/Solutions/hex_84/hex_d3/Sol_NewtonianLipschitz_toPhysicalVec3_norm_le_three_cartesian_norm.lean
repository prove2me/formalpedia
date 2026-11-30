-- Prove2me | solution 1 for NewtonianLipschitz.toPhysicalVec3_norm_le_three_cartesian_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T03:39:02.607032+00:00
-- url     : https://prove2.me/submissions/1d77860d-5bd7-4e2c-84eb-61aa187abf01

module
public import Definitions.hex_8a.hex_be.Def_NewtonianLipschitz_Basic
public import Definitions.hex_fc.hex_33.Def_NewtonianLipschitz_Norms
public import Theorems.hex_23.hex_a4.Thm_NewtonianLipschitz_euclideanRadius_le_three_mul_cartesian_norm
public import Theorems.hex_79.hex_47.Thm_NewtonianLipschitz_euclideanRadius_eq_physical_norm


set_option autoImplicit true
@[expose] public section
public section
open scoped NNReal Topology InnerProductSpace
open NewtonianLipschitz
namespace NewtonianLipschitz
theorem _root_.solution (x : Vec3) :
    ‖toPhysicalVec3 x‖ ≤ 3 * ‖x‖ := by
  rw [← euclideanRadius_eq_physical_norm]
  exact euclideanRadius_le_three_mul_cartesian_norm x
end NewtonianLipschitz
