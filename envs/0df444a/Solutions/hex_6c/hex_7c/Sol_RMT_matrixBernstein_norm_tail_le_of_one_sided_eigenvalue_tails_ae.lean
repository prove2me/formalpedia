-- Prove2me | solution 1 for RMT.matrixBernstein_norm_tail_le_of_one_sided_eigenvalue_tails_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:38.819046+00:00
-- url     : https://prove2.me/submissions/0bcd48e3-7f23-4206-9eef-201d19256633

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_8a.hex_be.Thm_RMT_matrixBernsteinTailBound_eq_two_mul_oneSided
import Theorems.hex_d2.hex_c0.Thm_RMT_probability_real_le_of_ae_subset_union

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
    (μ : Measure Ω) [IsProbabilityMeasure μ] {σ_sq K t : ℝ} (ht : 0 ≤ t)
    (hsubset : matrixBernsteinNormEventAESubsetUpperLower μ hn X)
    (hupper :
      (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤
        matrixBernsteinOneSidedTailBound n σ_sq K t)
    (hlower :
      (μ (matrixBernsteinLowerTailEvent hn X t)).toReal ≤
        matrixBernsteinOneSidedTailBound n σ_sq K t) :
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
      matrixBernsteinTailBound n σ_sq K t := by
  have hprob :=
    probability_real_le_of_ae_subset_union (μ := μ)
      (s := {ω | ‖matrixBernsteinSum X ω‖ ≥ t})
      (u := matrixBernsteinUpperTailEvent hn X t)
      (v := matrixBernsteinLowerTailEvent hn X t)
      (a := matrixBernsteinOneSidedTailBound n σ_sq K t)
      (b := matrixBernsteinOneSidedTailBound n σ_sq K t)
      (hsubset t ht) hupper hlower
  calc
    (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal
        ≤ matrixBernsteinOneSidedTailBound n σ_sq K t +
          matrixBernsteinOneSidedTailBound n σ_sq K t := hprob
    _ = matrixBernsteinTailBound n σ_sq K t := by
          rw [matrixBernsteinTailBound_eq_two_mul_oneSided]
          ring
end RMT
