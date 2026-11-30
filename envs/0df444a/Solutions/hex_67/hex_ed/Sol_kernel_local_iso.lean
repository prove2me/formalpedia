-- Prove2me | solution 1 for kernel_local_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T05:35:38.920283+00:00
-- url     : https://prove2.me/submissions/c4022fbf-7b28-4a78-8ddc-5d0e15dfee46

import Mathlib
import Definitions.hex_c3.hex_c2.Def_Formalism_PeriodIntegrals_KerIso
import Definitions.hex_93.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeIsomorphism_KerLocIsoOfNormOne
import Definitions.hex_97.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalLatticeIsomorphism_NormOne
import Definitions.hex_fc.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerLocIso
import Theorems.hex_f9.hex_64.Thm_PI_KLW_kerLocIso_of_normOne
import Theorems.hex_5f.hex_d7.Thm_PI_KLW_normOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.KerIso.LocIso := PI.KLW.kerLocIso_of_normOne PI.KLW.normOne
