-- Prove2me | solution 1 for RMT.matrixOperatorNorm_event_subset_quarter_centered_quadratic_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:05.608466+00:00
-- url     : https://prove2.me/submissions/39afe716-fb99-419c-b700-d03522737fe0

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_fd.hex_e4.Thm_RMT_matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {u : ℝ}
    (N : CenteredMatrixBilinearNet n n (1 / 4))
    (hA_symm : ∀ ω, (randomMatrix A ω).IsSymm) (hu : 0 ≤ u) :
    {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)} ⊆
      ⋃ x ∈ N.domainNet,
        {ω | u < |inner ℝ ((randomMatrix A ω).toEuclideanLin x) x|} := by
  intro ω hω
  by_contra hω_union
  have hnet : ∀ x ∈ N.domainNet,
      |inner ℝ ((randomMatrix A ω).toEuclideanLin x) x| ≤ u := by
    intro x hx
    have hnot_x :
        ω ∉ {ω | u < |inner ℝ ((randomMatrix A ω).toEuclideanLin x) x|} := by
      intro hmem
      exact hω_union (Set.mem_iUnion₂.mpr ⟨x, hx, hmem⟩)
    exact le_of_not_gt (by simpa using hnot_x)
  have hnorm :
      matrixOperatorNorm (randomMatrix A ω) ≤ 2 * u :=
    matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
      (randomMatrix A ω) (hA_symm ω) N hu hnet
  exact (not_le_of_gt hω) hnorm
end RMT
