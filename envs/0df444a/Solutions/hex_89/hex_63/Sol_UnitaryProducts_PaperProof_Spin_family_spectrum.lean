-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.family_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:01.932918+00:00
-- url     : https://prove2.me/submissions/73b0ee23-4cc8-4278-8dd7-5d4bfdca7d88

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_2d.hex_98.Thm_UnitaryProducts_PaperProof_Spin_spectrum_pair_of_trace_det
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (ω θ s : ℝ) :
    spectrum ℂ (family ω θ s) = {((ω / 2 : ℝ) : ℂ), -((ω / 2 : ℝ) : ℂ)} := by
  apply spectrum_pair_of_trace_det
  · simp [Matrix.trace, family, axis, X, Y, Fin.sum_univ_two]
  · have htrig : (Real.cos (θ * s) : ℂ) ^ 2 + (Real.sin (θ * s) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ * s)
    simp [family, axis, X, Y, Matrix.det_fin_two, Complex.real_smul]
    ring_nf
    simp only [Complex.I_sq]
    push_cast at htrig ⊢
    linear_combination ((ω : ℂ) ^ 2 / 4) * htrig
end UnitaryProducts.PaperProof.Spin
