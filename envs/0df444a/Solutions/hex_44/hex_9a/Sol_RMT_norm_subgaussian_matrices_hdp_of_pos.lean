-- Prove2me | solution 1 for RMT.norm_subgaussian_matrices_hdp_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:49.111737+00:00
-- url     : https://prove2.me/submissions/aeb85379-03da-4dd8-9fcc-a9a203ade822

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_0c.hex_5a.Thm_RMT_matrixOperatorNorm_tail_le_of_max_psi2
import Theorems.hex_a9.hex_d9.Thm_RMT_probability_le_of_tail_real_le
import Theorems.hex_ca.hex_36.Thm_RMT_rectangular_net_tail_prefactor_le
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    norm_subgaussian_matrices_hdp A μ := by
  intro hA
  refine ⟨24, by norm_num, ?_⟩
  intro K hK_def hK t ht
  let S : ℝ := √(m : ℝ) + √(n : ℝ) + t
  have hSpos : 0 < S := by
    have hm_sqrt : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
    have hn_sqrt : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hu : 0 < 12 * K * S :=
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hK) hSpos
  have htail :=
    matrixOperatorNorm_tail_le_of_max_psi2 (m := m) (n := n) hm hn
      (A := A) (μ := μ) hA (K := K) (u := 12 * K * S) hK_def hK hu
  have htail_bound :
      (μ {ω | 24 * K * S < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
        2 * exp (-(t ^ 2)) := by
    have hpref :=
      rectangular_net_tail_prefactor_le (m := m) (n := n) (K := K) (t := t) hK ht
    have htail' := htail.trans hpref
    have htail'' :
        (μ {ω | K * (2 * (12 * S)) < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
          2 * exp (-(t ^ 2)) := by
      simpa [S, mul_assoc, mul_left_comm, mul_comm] using htail'
    have hthreshold : K * (2 * (12 * S)) = 24 * K * S := by ring
    simpa [hthreshold] using htail''
  have hprob :=
    probability_le_of_tail_real_le
      (μ := μ) (X := fun ω => matrixOperatorNorm (randomMatrix A ω))
      (B := 24 * K * S) (δ := 2 * exp (-(t ^ 2))) htail_bound
  simpa [S, mul_assoc, mul_left_comm, mul_comm] using hprob
end RMT
