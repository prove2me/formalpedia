-- Prove2me | solution 1 for GlobalTheory.T.termPairCountBound_of_siegelMassRatios
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:19:59.446486+00:00
-- url     : https://prove2.me/submissions/bdfb004c-0ad0-4820-9715-26cee85cc323

import Mathlib
import Definitions.hex_6c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermPairCountBoundOfSiegelMassRatios
import Mathlib
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PerRowC
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermPairCountBoundOfSiegelMassRatiosStatement
import Theorems.hex_0b.hex_76.Thm_GlobalTheory_TypeAsm_pair_count_bound_of_siegel_mass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Mass.MaxMass → Formalism.HermitianLatticesTheory.SiegelMassRatio → GlobalTheory.TypeAsm.PairsP := by
  first | exact @GlobalTheory.TypeAsm.pair_count_bound_of_siegel_mass | exact GlobalTheory.TypeAsm.pair_count_bound_of_siegel_mass | (intros; apply GlobalTheory.TypeAsm.pair_count_bound_of_siegel_mass <;> assumption)
end _root_.GlobalTheory.T
