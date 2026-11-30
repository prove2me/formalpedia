-- Prove2me | solution 1 for MassDataMassesW.kCompactOpen_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:16.07076+00:00
-- url     : https://prove2.me/submissions/635b0b49-72b5-408a-bd2d-157f49e22699

import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
import Theorems.hex_26.hex_dc.Thm_MassDataMassesW_KCptW_latHatOpen_of
import Theorems.hex_15.hex_83.Thm_MassDataMassesW_KCptW_latHatCompact_of
import Theorems.hex_11.hex_a4.Thm_MassDataMassesW_kCompactOpen_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW
open KCptW
namespace MassDataMassesW
theorem _root_.solution (hO : StdHatOpen) (hC : StdHatCompact) : KCompactOpen :=
  kCompactOpen_of (latHatOpen_of @hO) (latHatCompact_of @hC)
end MassDataMassesW
