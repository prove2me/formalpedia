-- Prove2me | solution 1 for LateralTheory.E.LevelsGenPf.LevelsGen_of_specLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:46:43.68696+00:00
-- url     : https://prove2.me/submissions/89bf30f5-6f89-4d1d-a777-e5691ee89cc4

import Definitions.hex_03.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits_QuotCop
import Definitions.hex_14.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits_TensCop
import Definitions.hex_62.hex_cb.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits_LevelsGenOfSpecLim
import Theorems.hex_2c.hex_31.Thm_LateralTheory_E_LevelsGenPf_LevelsGen_of
import Theorems.hex_80.hex_95.Thm_LateralTheory_E_LevelsGenPf_quotCop
import Theorems.hex_7c.hex_e6.Thm_LateralTheory_E_LevelsGenPf_tensCop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LevelsGenPf
namespace LateralTheory.E.LevelsGenPf
theorem _root_.solution (hS : SpecLim) : LateralTheory.E.LevelsPf.LevelsGen := LevelsGen_of tensCop quotCop hS
end LateralTheory.E.LevelsGenPf
