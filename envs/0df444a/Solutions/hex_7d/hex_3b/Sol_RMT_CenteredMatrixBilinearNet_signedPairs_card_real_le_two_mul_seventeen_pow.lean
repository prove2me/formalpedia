-- Prove2me | solution 1 for RMT.CenteredMatrixBilinearNet.signedPairs_card_real_le_two_mul_seventeen_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:09.732881+00:00
-- url     : https://prove2.me/submissions/573e7b2a-709b-45fa-b9c8-091f5fb93ef0

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_29.hex_73.Thm_RMT_centeredMatrixBilinearNet_card_product_le_seventeen_pow_add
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
namespace CenteredMatrixBilinearNet
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))))
    (hN_codomain :
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m)))) :
    (N.signedPairs.card : ℝ) ≤ 2 * 17 ^ (m + n) := by
  have hcard :=
    centeredMatrixBilinearNet_card_product_le_seventeen_pow_add hm hn N hN_domain hN_codomain
  calc
    (N.signedPairs.card : ℝ)
        = 2 * ((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ) := by
          simp [CenteredMatrixBilinearNet.signedPairs, CenteredMatrixBilinearNet.pairs,
            Finset.card_product, Nat.cast_mul, mul_comm]
    _ ≤ 2 * 17 ^ (m + n) :=
          mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2)
end CenteredMatrixBilinearNet
end RMT
