-- Prove2me | solution 1 for RMT.matrixOperatorNorm_tail_of_quarter_centered_quadratic_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:27.248044+00:00
-- url     : https://prove2.me/submissions/be6302ce-838b-433a-b7d6-6690e787c914

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_8a.hex_e2.Thm_RMT_matrixOperatorNorm_event_subset_quarter_centered_quadratic_net
import Theorems.hex_ef.hex_55.Thm_RMT_upperTriangleQuadraticForm_net_tail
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
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (N : CenteredMatrixBilinearNet n n (1 / 4))
    (hA_symm : ∀ ω, (randomMatrix A ω).IsSymm)
    (h_repr : ∀ ω x,
      inner ℝ ((randomMatrix A ω).toEuclideanLin x) x =
        ∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * (N.domainNet.card : ℝ) * exp (-u ^ 2 / (8 * K ^ 2)) := by
  let tailEvent : EuclideanSpace ℝ (Fin n) → Set Ω :=
    fun x => {ω |
      u < |∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω|}
  have hsubset :
      {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)} ⊆
        ⋃ x ∈ N.domainNet, tailEvent x := by
    intro ω hω
    have hdet :=
      matrixOperatorNorm_event_subset_quarter_centered_quadratic_net
        (A := A) (u := u) N hA_symm hu.le hω
    rcases Set.mem_iUnion₂.mp hdet with ⟨x, hx, hmem⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, by simpa [tailEvent, h_repr ω x] using hmem⟩
  have hnet :=
    upperTriangleQuadraticForm_net_tail
      (A := A) (μ := μ) (K := K) (u := u) N hK h_indep hA_subG hu
  calc
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal
        ≤ μ.real (⋃ x ∈ N.domainNet, tailEvent x) := by
          simpa [Measure.real] using
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
    _ ≤ 2 * (N.domainNet.card : ℝ) * exp (-u ^ 2 / (8 * K ^ 2)) := by
          simpa [tailEvent, Measure.real] using hnet
end RMT
