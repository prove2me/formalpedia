-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.spin_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:22:33.886569+00:00
-- url     : https://prove2.me/submissions/b3509ddc-835f-40d9-818f-c31c6370ce29

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_e9.hex_76.Thm_UnitaryProducts_PaperProof_Spin_spin_distance_matrix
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
theorem _root_.solution {d : ℕ} [NeZero d]
    {N M : Matrix (Fin d) (Fin d) ℂ}
    (hN : N.IsHermitian) (hM : M.IsHermitian)
    (hNN : N * N = 1) (hMM : M * M = 1)
    (φ : ℝ) (hNM : N * M + M * N = (2 * Real.cos φ : ℂ) • 1)
    (a b : ℝ) :
    ‖evol N a - evol M b‖ ^ 2 =
      2 - 2 * Real.cos a * Real.cos b - 2 * Real.sin a * Real.sin b * Real.cos φ := by
  let r := 2 - 2 * Real.cos a * Real.cos b -
    2 * Real.sin a * Real.sin b * Real.cos φ
  have he := spin_distance_matrix hN hM hNN hMM φ hNM a b
  have hpos : 0 ≤ ((star (evol N a - evol M b) * (evol N a - evol M b)) 0 0).re := by
    change 0 ≤ (∑ k, star ((evol N a - evol M b) k 0) *
      (evol N a - evol M b) k 0).re
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro k _
    simp only [Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  rw [he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at hpos
  have hr : 0 ≤ r := hpos
  have hn := congrArg norm he
  rw [CStarRing.norm_star_mul_self, norm_smul, norm_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hn
  simpa only [pow_two] using hn
end UnitaryProducts.PaperProof.Spin
