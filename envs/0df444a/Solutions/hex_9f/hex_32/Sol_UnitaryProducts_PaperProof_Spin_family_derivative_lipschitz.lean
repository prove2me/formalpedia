-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.family_derivative_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:31.70003+00:00
-- url     : https://prove2.me/submissions/4f773b1d-1961-43fc-b2f6-ae49596778dc

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_18.hex_43.Thm_UnitaryProducts_PaperProof_Spin_norm_axis
public import Theorems.hex_ed.hex_94.Thm_UnitaryProducts_PaperProof_Spin_familySlope_derivative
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
theorem _root_.solution {ω : ℝ} (hω : 0 ≤ ω) (θ s t : ℝ) :
    ‖familySlope ω θ t - familySlope ω θ s‖ ≤ ω * θ ^ 2 / 2 * |t - s| := by
  have hbound (x : ℝ) : ‖-(θ ^ 2) • family ω θ x‖ ≤ ω * θ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _),
      family, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ω / 2),
      norm_axis, mul_one]
    exact le_of_eq (by ring)
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (familySlope_derivative ω θ x).hasDerivWithinAt)
      (fun x _ ↦ hbound x) (mem_univ s) (mem_univ t)
end UnitaryProducts.PaperProof.Spin
