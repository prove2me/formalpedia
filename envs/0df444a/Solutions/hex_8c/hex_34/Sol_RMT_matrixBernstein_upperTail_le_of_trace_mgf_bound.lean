-- Prove2me | solution 1 for RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:27.079064+00:00
-- url     : https://prove2.me/submissions/4a88c658-5041-41de-a506-5fccf451da73

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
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
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {l t B : ℝ}
    (htrace_nonneg : 0 ≤ᵐ[μ]
      fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)))
    (htrace_int : Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ)
    (hdom : ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (l * t) ≤
          Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)))
    (hmgf : matrixBernsteinTraceMgf μ X l ≤ B) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤ Real.exp (-(l * t)) * B := by
  let f : Ω → ℝ := fun ω =>
    Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))
  let ε : ℝ := Real.exp (l * t)
  let s : Set Ω := matrixBernsteinUpperTailEvent hn X t
  let r : Set Ω := {ω | ε ≤ f ω}
  have hεpos : 0 < ε := Real.exp_pos _
  have hs_le_r : μ s ≤ μ r := by
    apply measure_mono_ae
    filter_upwards [hdom] with ω hω hωs
    exact hω hωs
  have hs_real_le_r : (μ s).toReal ≤ μ.real r := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ r) hs_le_r
  have hmarkov : ε * μ.real r ≤ ∫ ω, f ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := f)
      (by simpa [f] using htrace_nonneg) (by simpa [f] using htrace_int) ε
  have hs_mul_le : ε * (μ s).toReal ≤ ∫ ω, f ω ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left hs_real_le_r (le_of_lt hεpos)
    exact hmul.trans hmarkov
  have hs_le_integral : (μ s).toReal ≤ ε⁻¹ * (∫ ω, f ω ∂μ) :=
    (le_inv_mul_iff₀ hεpos).mpr hs_mul_le
  have hs_le_B : (μ s).toReal ≤ ε⁻¹ * B := by
    exact hs_le_integral.trans
      (mul_le_mul_of_nonneg_left (by simpa [f, matrixBernsteinTraceMgf] using hmgf)
        (inv_nonneg.mpr (le_of_lt hεpos)))
  simpa [s, ε, f, Real.exp_neg, mul_comm, mul_left_comm, mul_assoc] using hs_le_B
end RMT
