-- Prove2me | solution 1 for RMT.matrixOperatorNorm_tail_of_quarter_centered_bilinear_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:01.675238+00:00
-- url     : https://prove2.me/submissions/8b936da1-4a8f-4c40-9cbf-e3474b1e7b26

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_81.hex_e0.Thm_RMT_norm_le_one_of_mem_euclideanUnitBall
import Theorems.hex_60.hex_b2.Thm_RMT_matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net
import Theorems.hex_10.hex_48.Thm_RMT_inner_randomMatrix_tail_of_norm_le_one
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
theorem _root_.solution {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (N : CenteredMatrixBilinearNet m n (1 / 4)) (hK : 0 < K)
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * ((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ) *
        exp (-u ^ 2 / (2 * K ^ 2)) := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    N.domainNet ×ˢ N.codomainNet
  let tailEvent : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → Set Ω :=
    fun p => {ω | u < |inner ℝ ((randomMatrix A ω).toEuclideanLin p.1) p.2|}
  have hsubset :
      {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)} ⊆
        ⋃ p ∈ s, tailEvent p := by
    intro ω hω
    by_contra hω_union
    have hnet : ∀ x ∈ N.domainNet, ∀ y ∈ N.codomainNet,
        |inner ℝ ((randomMatrix A ω).toEuclideanLin x) y| ≤ u := by
      intro x hx y hy
      have hnot_pair : ω ∉ tailEvent (x, y) := by
        intro hmem
        exact hω_union
          (Set.mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hmem⟩)
      exact le_of_not_gt (by simpa [tailEvent] using hnot_pair)
    have hnorm :
        matrixOperatorNorm (randomMatrix A ω) ≤ 2 * u :=
      matrixOperatorNorm_le_two_mul_of_quarter_centered_bilinear_net
        (randomMatrix A ω) N hu.le hnet
    exact (not_le_of_gt hω) hnorm
  have htail_each :
      ∀ p ∈ s, μ.real (tailEvent p) ≤ 2 * exp (-u ^ 2 / (2 * K ^ 2)) := by
    intro p hp
    obtain ⟨hp_dom, hp_cod⟩ := Finset.mem_product.mp hp
    have hp_dom_norm : ‖p.1‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.domain_subset_unitBall hp_dom)
    have hp_cod_norm : ‖p.2‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.codomain_subset_unitBall hp_cod)
    have hmono :
        μ.real (tailEvent p) ≤
          (μ {ω | u ≤ |inner ℝ ((randomMatrix A ω).toEuclideanLin p.1) p.2|}).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)
      intro ω hω
      exact le_of_lt (by simpa [tailEvent] using hω)
    exact hmono.trans
      (inner_randomMatrix_tail_of_norm_le_one
        (A := A) (μ := μ) (K := K) hK h_indep hA_subG
        hp_dom_norm hp_cod_norm hu)
  calc
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal
        ≤ μ.real (⋃ p ∈ s, tailEvent p) := by
          simpa [Measure.real] using
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
    _ ≤ ∑ p ∈ s, μ.real (tailEvent p) :=
          measureReal_biUnion_finset_le s tailEvent
    _ ≤ ∑ p ∈ s, 2 * exp (-u ^ 2 / (2 * K ^ 2)) := by
          exact Finset.sum_le_sum fun p hp => htail_each p hp
    _ = ((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ) *
          (2 * exp (-u ^ 2 / (2 * K ^ 2))) := by
          simp [s, Finset.card_product, nsmul_eq_mul]
    _ = 2 * ((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ) *
          exp (-u ^ 2 / (2 * K ^ 2)) := by ring
end RMT
