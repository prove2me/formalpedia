-- Prove2me | solution 1 for uMultOne_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:40:23.506621+00:00
-- url     : https://prove2.me/submissions/592ce10d-8f8c-4750-8726-92040ed47d03

import Definitions.hex_42.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitarySecondCountable_Assembly
import Definitions.hex_dd.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompactGelfandAverage_GelfCptOf
import Definitions.hex_ec.hex_9c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GelfSpan
import Definitions.hex_09.hex_78.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GelfConv
import Definitions.hex_a4.hex_7d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UConjT
import Definitions.hex_7b.hex_65.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CommMult
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Theorems.hex_eb.hex_cf.Thm_gelfCpt_closed
import Theorems.hex_91.hex_77.Thm_PI_UMultOne_UnitaryGroupMassFormula_uMultOne_of
import Theorems.hex_28.hex_0b.Thm_commutant_multiplicity_one
import Theorems.hex_da.hex_57.Thm_unitary_conj_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UMultOne.MultOne :=
  PI.UMultOne.UnitaryGroupMassFormula.uMultOne_of unitary_conj_transpose gelfCpt_closed commutant_multiplicity_one
