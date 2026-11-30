-- Prove2me | solution 1 for RMT.matrixBernstein_lieb_recursion_of_independent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:06.274164+00:00
-- url     : https://prove2.me/submissions/1b3e5d6c-283e-4509-80fa-48ae1edce342

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_6d.hex_a3.Thm_RMT_measurableSet_matrix_isHermitian
import Theorems.hex_c9.hex_3b.Thm_RMT_measurableSet_matrix_norm_le
import Theorems.hex_38.hex_95.Thm_RMT_matrixBernsteinIndividualMgf_piFamily
import Theorems.hex_0c.hex_9e.Thm_RMT_matrixBernstein_lieb_recursion_pi_with_shift
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (htrace_int :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ) :
    matrixBernsteinTraceMgf μ X l ≤
      Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)) := by
  let Mat : Type := Matrix (Fin n) (Fin n) ℝ
  letI : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat
  let μs : Fin N → Measure Mat := fun i => μ.map (X i)
  let φ : Ω → Fin N → Mat := fun ω i => X i ω
  let g : (Fin N → Mat) → ℝ :=
    fun p => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum matrixBernsteinPiFamily p))
  have hX_ae : ∀ i, AEMeasurable (X i) μ := by
    intro i
    exact (h_integrable i).aestronglyMeasurable.aemeasurable
  haveI : ∀ i, IsProbabilityMeasure (μs i) := by
    intro i
    dsimp [μs]
    exact Measure.isProbabilityMeasure_map (hX_ae i)
  have hφ : AEMeasurable φ μ :=
    aemeasurable_pi_lambda _ hX_ae
  have hmap_eq : μ.map φ = Measure.pi μs := by
    unfold MatrixBernsteinIndependent at h_independent
    simpa [φ, μs, Mat] using
      (iIndepFun.map_fun_eq_pi_map hX_ae h_independent)
  have h_integrable_map :
      ∀ i, Integrable (fun A : Mat => A) (μs i) := by
    intro i
    have h_id : AEStronglyMeasurable (fun A : Mat => A) (μ.map (X i)) :=
      aestronglyMeasurable_id
    simpa [μs, Function.comp_def] using
      (integrable_map_measure h_id (hX_ae i)).2 (h_integrable i)
  have h_symmetric_map : ∀ i, ∀ᵐ A ∂μs i, A.IsHermitian := by
    intro i
    simpa [μs] using
      (ae_map_iff (hX_ae i) (p := fun A : Mat => A.IsHermitian)
        measurableSet_matrix_isHermitian).2 (hX_symmetric i)
  have h_norm_bound_map : ∀ i, ∀ᵐ A ∂μs i, ‖A‖ ≤ K := by
    intro i
    simpa [μs] using
      (ae_map_iff (hX_ae i) (p := fun A : Mat => ‖A‖ ≤ K)
        measurableSet_matrix_norm_le).2 (h_norm_bound i)
  have hg : AEStronglyMeasurable g (μ.map φ) := by
    letI : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat
    have hsum :
        Continuous (fun p : Fin N → Mat => matrixBernsteinSum matrixBernsteinPiFamily p) := by
      unfold matrixBernsteinSum matrixBernsteinPiFamily
      fun_prop
    have hinside :
        Continuous (fun p : Fin N → Mat =>
          l • matrixBernsteinSum matrixBernsteinPiFamily p) :=
      (continuous_const_smul l).comp hsum
    have hexp :
        Continuous (fun p : Fin N → Mat =>
          NormedSpace.exp (l • matrixBernsteinSum matrixBernsteinPiFamily p)) :=
      NormedSpace.exp_continuous.comp hinside
    have htrace : Continuous (fun A : Mat => Matrix.trace A) := by
      fun_prop
    exact (htrace.comp hexp).aestronglyMeasurable
  have htrace_comp_int : Integrable (g ∘ φ) μ := by
    convert htrace_int using 1
    ext ω
    simp [g, φ, matrixBernsteinSum]
  have hmap_int : Integrable g (μ.map φ) :=
    (integrable_map_measure hg hφ).2 htrace_comp_int
  have hprod_int : Integrable g (Measure.pi μs) := by
    rwa [← hmap_eq]
  have hprod_int_shift :
      Integrable
        (fun p : Fin N → Mat =>
          Matrix.trace
            (NormedSpace.exp ((0 : Mat) + l • matrixBernsteinSum matrixBernsteinPiFamily p)))
        (Measure.pi μs) := by
    simpa [g] using hprod_int
  have hprod_bound :
      matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l ≤
        Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) := by
    simpa [matrixBernsteinTraceMgf] using
      (matrixBernstein_lieb_recursion_pi_with_shift
        (μs := μs) (K := K) (l := l)
        (H := (0 : Mat)) (by simp)
        h_integrable_map h_symmetric_map h_norm_bound_map hprod_int_shift)
  have hmgf_eq :
      ∀ i,
        matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
          matrixBernsteinIndividualMgf μ X l i := by
    intro i
    let f : Mat → Mat := fun A => NormedSpace.exp (l • A)
    have hf_meas : AEStronglyMeasurable f (μ.map (X i)) :=
      (NormedSpace.exp_continuous.comp (continuous_const_smul l)).aestronglyMeasurable
    calc
      matrixBernsteinIndividualMgf (Measure.pi μs) matrixBernsteinPiFamily l i =
          ∫ A : Mat, NormedSpace.exp (l • A) ∂μs i := by
            rw [matrixBernsteinIndividualMgf_piFamily]
      _ = ∫ ω, NormedSpace.exp (l • X i ω) ∂μ := by
            simpa [μs, f, Mat] using integral_map (hX_ae i) hf_meas
      _ = matrixBernsteinIndividualMgf μ X l i := rfl
  have hlog_eq :
      matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l =
        matrixBernsteinLogMgfSum μ X l := by
    unfold matrixBernsteinLogMgfSum
    exact Finset.sum_congr rfl fun i _ => by rw [hmgf_eq i]
  have htrace_eq :
      matrixBernsteinTraceMgf μ X l =
        matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l := by
    calc
      matrixBernsteinTraceMgf μ X l = ∫ ω, g (φ ω) ∂μ := by
          simp [matrixBernsteinTraceMgf, g, φ, matrixBernsteinSum]
      _ = ∫ p : Fin N → Mat, g p ∂μ.map φ := by
          exact (integral_map hφ hg).symm
      _ = ∫ p : Fin N → Mat, g p ∂Measure.pi μs := by
          rw [hmap_eq]
      _ = matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l := by
          simp [matrixBernsteinTraceMgf, g]
  calc
    matrixBernsteinTraceMgf μ X l =
        matrixBernsteinTraceMgf (Measure.pi μs) matrixBernsteinPiFamily l := htrace_eq
    _ ≤ Matrix.trace
          (NormedSpace.exp
            (matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) :=
        hprod_bound
    _ = Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)) := by
        rw [hlog_eq]
end RMT
