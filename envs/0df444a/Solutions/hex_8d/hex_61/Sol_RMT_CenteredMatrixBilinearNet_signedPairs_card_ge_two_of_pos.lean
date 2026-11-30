-- Prove2me | solution 1 for RMT.CenteredMatrixBilinearNet.signedPairs_card_ge_two_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:06.125929+00:00
-- url     : https://prove2.me/submissions/50896f37-5dd4-4bd2-bc24-5fa211580224

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_94.hex_a6.Thm_RMT_CenteredMatrixBilinearNet_pairs_nonempty_of_pos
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
theorem _root_.solution {m n : ℕ} {ε : ℝ}
    (N : CenteredMatrixBilinearNet m n ε) (hm : 0 < m) (hn : 0 < n) :
    2 ≤ N.signedPairs.card := by
  have hpairs : N.pairs.Nonempty := N.pairs_nonempty_of_pos hm hn
  have hpairs_one : 1 ≤ N.pairs.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hpairs)
  have hmul : 1 * 2 ≤ N.pairs.card * 2 := Nat.mul_le_mul_right 2 hpairs_one
  simpa [CenteredMatrixBilinearNet.signedPairs, Finset.card_product] using hmul
end CenteredMatrixBilinearNet
end RMT
