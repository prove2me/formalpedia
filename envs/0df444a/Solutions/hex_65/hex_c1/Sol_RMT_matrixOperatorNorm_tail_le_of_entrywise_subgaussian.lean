-- Prove2me | solution 1 for RMT.matrixOperatorNorm_tail_le_of_entrywise_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:39.841252+00:00
-- url     : https://prove2.me/submissions/accb56f1-0934-477a-8aaa-1f9fbd4a13e6

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_36.hex_dc.Thm_RMT_exists_quarter_centeredMatrixBilinearNet
import Theorems.hex_29.hex_73.Thm_RMT_centeredMatrixBilinearNet_card_product_le_seventeen_pow_add
import Theorems.hex_56.hex_79.Thm_RMT_matrixOperatorNorm_tail_of_quarter_centered_bilinear_net

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ (m + n) * exp (-u ^ 2 / (2 * K ^ 2)) := by
  obtain ⟨N, hN_domain, hN_codomain⟩ := exists_quarter_centeredMatrixBilinearNet m n
  have htail :=
    matrixOperatorNorm_tail_of_quarter_centered_bilinear_net
      (A := A) (μ := μ) (K := K) (u := u) N hK h_indep hA_subG hu
  have hcard :=
    centeredMatrixBilinearNet_card_product_le_seventeen_pow_add hm hn N hN_domain hN_codomain
  have hfactor :
      2 * ((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ) *
          exp (-u ^ 2 / (2 * K ^ 2)) ≤
        2 * 17 ^ (m + n) * exp (-u ^ 2 / (2 * K ^ 2)) := by
    have hleft :
        2 * ((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ) ≤
          2 * 17 ^ (m + n) :=
      mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right hleft (le_of_lt (exp_pos _))
  exact htail.trans hfactor
end RMT
