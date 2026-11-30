-- Prove2me | solution 1 for orthogonalCentral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T09:56:46.805705+00:00
-- url     : https://prove2.me/submissions/ef7142d3-36b0-4233-a1d7-7416612b1856

import Mathlib
import Definitions.hex_95.hex_93.Def_Formalism_PeriodIntegrals_CharIdem
import Definitions.hex_53.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Development
import Definitions.hex_31.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Central
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_c3.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_CoeffMulCharIdem
import Definitions.hex_fc.hex_1c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CharIdem
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central
import Theorems.hex_59.hex_70.Thm_PI_CharIdemW_charIdem_of
import Theorems.hex_33.hex_6f.Thm_PI_CharIdemW_mulEq_of
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.CharIdem.CharIdem :=
  PI.CharIdemW.charIdem_of PI.CharIdemW.central PI.CharIdemW.scalar
    (PI.CharIdemW.mulEq_of PI.CharIdemW.scalar)
