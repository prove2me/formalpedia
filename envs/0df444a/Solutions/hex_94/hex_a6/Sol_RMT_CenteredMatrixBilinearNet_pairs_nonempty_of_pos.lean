-- Prove2me | solution 1 for RMT.CenteredMatrixBilinearNet.pairs_nonempty_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:35.120543+00:00
-- url     : https://prove2.me/submissions/0c674628-58a9-41be-b8f9-a533de77114d

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_25.hex_21.Thm_RMT_MatrixBilinearNet_domainNet_nonempty_of_pos
import Theorems.hex_58.hex_c8.Thm_RMT_MatrixBilinearNet_codomainNet_nonempty_of_pos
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
    N.pairs.Nonempty := by
  have hdomain : N.domainNet.Nonempty :=
    N.toMatrixBilinearNet.domainNet_nonempty_of_pos hn
  have hcodomain : N.codomainNet.Nonempty :=
    N.toMatrixBilinearNet.codomainNet_nonempty_of_pos hm
  simpa [CenteredMatrixBilinearNet.pairs] using hdomain.product hcodomain
end CenteredMatrixBilinearNet
end RMT
