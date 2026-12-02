-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.angleAxis_rotation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:48:26.952622+00:00
-- url     : https://prove2.me/submissions/b402255a-fc51-41af-9bd8-9e5e1f32c827

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_2a.hex_e3.Thm_UnitaryProducts_PaperProof_Spin_xz_angle_relations


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (α t : ℝ) :
    evol (angleAxis α) t = (Real.cos t : ℂ) • 1 -
      (I * Real.sin t : ℂ) • angleAxis α :=
  evol_involution (xz_angle_relations α).1 (xz_angle_relations α).2 t
end UnitaryProducts.PaperProof.Spin
