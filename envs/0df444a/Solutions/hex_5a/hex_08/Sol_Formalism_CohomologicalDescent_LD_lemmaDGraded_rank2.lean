-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LD.lemmaDGraded_rank2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T00:03:01.935377+00:00
-- url     : https://prove2.me/submissions/0e46e82f-5f2b-4a66-a2d3-1e413078aa05

import Definitions.hex_c1.hex_d4.Def_Formalism_PieriBlockIdeals_StatementLD
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Theorems.hex_70.hex_6a.Thm_Formalism_CohomologicalDescent_LD_ld_rank2_core
import Theorems.hex_7f.hex_4b.Thm_Formalism_CohomologicalDescent_LD_ld_blockWt2
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LD
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LD
theorem _root_.solution : LemmaDGraded_rank2 := by
  intro l w y ξ hl hy _ i' eL _ i μ hd _
  have hd' : μ 0 + i = w := by simpa [IsDepth] using hd
  rw [ld_blockWt2]
  exact ld_rank2_core l w y hl hy eL i μ hd'
end Formalism.CohomologicalDescent.LD
