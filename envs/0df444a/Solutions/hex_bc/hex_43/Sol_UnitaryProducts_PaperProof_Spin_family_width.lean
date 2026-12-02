-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.family_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:40.003666+00:00
-- url     : https://prove2.me/submissions/0cb3253d-4b8c-45b6-b1ba-487635561a7a

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_18.hex_43.Thm_UnitaryProducts_PaperProof_Spin_norm_axis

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
theorem _root_.solution {ω : ℝ} (hω : 0 ≤ ω) (θ s : ℝ) (i j : Fin 2) :
    |(family_hermitian ω θ s).eigenvalues i - (family_hermitian ω θ s).eigenvalues j| ≤ ω := by
  have hnorm : ‖family ω θ s‖ = ω / 2 := by
    rw [family, norm_smul, norm_axis, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ω / 2)]
  have hi := spectrum.norm_le_norm_of_mem ((family_hermitian ω θ s).eigenvalues_mem_spectrum_real i)
  have hj := spectrum.norm_le_norm_of_mem ((family_hermitian ω θ s).eigenvalues_mem_spectrum_real j)
  rw [hnorm, Real.norm_eq_abs] at hi hj
  exact (abs_sub _ _).trans (by linarith)
end UnitaryProducts.PaperProof.Spin
