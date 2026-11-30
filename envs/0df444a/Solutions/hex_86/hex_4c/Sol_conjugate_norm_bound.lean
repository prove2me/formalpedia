-- Prove2me | solution 1 for conjugate_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:24:59.202615+00:00
-- url     : https://prove2.me/submissions/580e68ee-824f-492d-8375-ebae2b333f5f

import Mathlib
import Definitions.hex_18.hex_a1.Def_Formalism_PeriodIntegrals_BeConjNorm
import Definitions.hex_73.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_BeConjNormOfIntInv
import Definitions.hex_12.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_MemIntegerRingIffNormLeOne
import Definitions.hex_a6.hex_26.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BeConjNorm
import Theorems.hex_23.hex_ce.Thm_PI_BeConjNormW_beConjNorm_of_intInv
import Theorems.hex_40.hex_ab.Thm_PI_BeConjNormW_inverse_integral_padic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.BeConjNorm.BeConjNorm :=
  PI.BeConjNormW.beConjNorm_of_intInv PI.BeConjNormW.inverse_integral_padic
