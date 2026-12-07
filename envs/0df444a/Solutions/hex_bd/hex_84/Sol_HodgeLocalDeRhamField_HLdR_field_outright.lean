-- Prove2me | solution 1 for HodgeLocalDeRhamField.HLdR.field_outright
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:54:41.462733+00:00
-- url     : https://prove2.me/submissions/28b35751-3d21-44b0-b8d6-ca98dee64ec4

import Definitions.hex_a3.hex_e5.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_FieldOfLeaves
import Definitions.hex_8e.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobPowRead
import Definitions.hex_c2.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTatePeriodNotFilteredStatement
import Definitions.hex_65.hex_6d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_HeckeLAdicCharacters_Outright
import Theorems.hex_b5.hex_d5.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_tilt_period
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_T_lubin_tate_period_not_filtered
import Theorems.hex_2a.hex_d9.Thm_PositivityTheory_SecR_Hladr2_field_of_leaves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HodgeLocalDeRhamField HodgeLocalDeRhamField.HLdR
namespace HodgeLocalDeRhamField.HLdR
theorem _root_.solution : GlobalTheory.Published.HeckeLAdicCharacterDeRham :=
  PositivityTheory.SecR.Hladr2.field_of_leaves @GlobalTheory.CompanionTheory.LTPer.Tilt.tilt_period @GlobalTheory.T.lubin_tate_period_not_filtered
end HodgeLocalDeRhamField.HLdR
