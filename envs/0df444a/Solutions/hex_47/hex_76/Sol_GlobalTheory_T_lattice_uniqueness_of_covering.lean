-- Prove2me | solution 1 for GlobalTheory.T.lattice_uniqueness_of_covering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:22:36.120007+00:00
-- url     : https://prove2.me/submissions/d1371499-6dfa-4021-bfc4-8388a30f4619

import Mathlib
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport
import Definitions.hex_7d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCoveringStatement
import Theorems.hex_bf.hex_9c.Thm_GlobalTheory_ChainPts_LatUniq_latUniqueSt_of_classicalTheorems


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ChainPts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.ChainPts.LatUniqueSt := by
  first | exact @GlobalTheory.ChainPts.LatUniq.latUniqueSt_of_classicalTheorems | exact GlobalTheory.ChainPts.LatUniq.latUniqueSt_of_classicalTheorems | (intros; apply GlobalTheory.ChainPts.LatUniq.latUniqueSt_of_classicalTheorems <;> assumption)
end _root_.GlobalTheory.T
