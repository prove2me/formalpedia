-- Prove2me | solution 1 for adUnimod_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:22:38.688548+00:00
-- url     : https://prove2.me/submissions/b894cea6-f055-4711-82ea-9a28a136d6be

import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_25.hex_12.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_AdUnimod
import Theorems.hex_ec.hex_c5.Thm_PI_WAU_adUnimod_of
import Theorems.hex_e4.hex_ac.Thm_PI_WAU_compact_countable
import Theorems.hex_83.hex_e6.Thm_PI_WAU_kg_subgroup
import Theorems.hex_15.hex_32.Thm_PI_WAU_maximal_compact_isCompact
import Theorems.hex_32.hex_3d.Thm_PI_adelic_index_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.AdUnimod :=
  PI.WAU.adUnimod_of PI.WAU.kg_subgroup PI.WAU.maximal_compact_isCompact PI.WAU.compact_countable PI.adelic_index_eq
