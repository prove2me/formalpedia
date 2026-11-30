-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LA.lattice_z_rank_two_two_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T23:55:11.246895+00:00
-- url     : https://prove2.me/submissions/1fe48cb3-44b9-4e92-bb87-5cd397f0f56c

import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_44.hex_f3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PadicValIntProdElevenMultiples
import Definitions.hex_0e.hex_e2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_JointExactExponentStopHigh
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Theorems.hex_9a.hex_83.Thm_Formalism_CohomologicalDescent_LA_la_eExp_r2n2
import Theorems.hex_72.hex_ff.Thm_Formalism_CohomologicalDescent_LA_sharp_rank_two_two_columns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LA
theorem _root_.solution : LemmaAZ_r2n2 := by
  unfold LemmaAZ_r2n2
  intro hn ν hν l hl
  rw [la_eExp_r2n2]
  exact (sharp_rank_two_two_columns hn ν hν l _ hl).mpr le_rfl
end Formalism.CohomologicalDescent.LA
