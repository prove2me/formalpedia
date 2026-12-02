-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.family_derivWithin_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:24:26.56583+00:00
-- url     : https://prove2.me/submissions/ae6d1922-0118-4a4d-943a-04b65e5a396d

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_18.hex_43.Thm_UnitaryProducts_PaperProof_Spin_norm_axis
public import Theorems.hex_3e.hex_84.Thm_UnitaryProducts_PaperProof_Spin_family_derivative

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω : ℝ} (hω : 0 ≤ ω) (θ : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (family ω θ) (Icc (0 : ℝ) 1) s‖ = ω * |θ| / 2 := by
  rw [((family_derivative ω θ s).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) s hs)), norm_smul, norm_axis, mul_one,
    Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hω, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
end UnitaryProducts.PaperProof.Spin
