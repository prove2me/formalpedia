-- Prove2me | solution 1 for GlobalTheory.T.residue_count_of_ss_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:21:30.38424+00:00
-- url     : https://prove2.me/submissions/e5dcf168-ce31-49d9-b200-887d4cfde295

import Mathlib
import Definitions.hex_3d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCountOfSsRank
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_ec.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCountOfSsRankStatement
import Theorems.hex_46.hex_9b.Thm_GlobalTheory_ResidualRankCount_residual_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ValRingModel → SSList → SSRankUnique → ResCount := by
  first | exact @GlobalTheory.ResidualRankCount.residual_count | exact GlobalTheory.ResidualRankCount.residual_count | (intros; apply GlobalTheory.ResidualRankCount.residual_count <;> assumption)
end _root_.GlobalTheory.T
