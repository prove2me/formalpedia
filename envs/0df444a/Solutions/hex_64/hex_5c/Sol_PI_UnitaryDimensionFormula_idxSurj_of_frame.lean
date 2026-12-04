-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.idxSurj_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:52:25.857488+00:00
-- url     : https://prove2.me/submissions/c4c4b13c-bec3-4c28-b754-454aa488e9fe

import Mathlib
import Definitions.hex_13.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDAsm
import Definitions.hex_d4.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDAdP
import Definitions.hex_3d.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDSI
import Definitions.hex_fa.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDMatP
import Definitions.hex_8f.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxADAlg
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAJacE
import Definitions.hex_10.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxKLevi
import Definitions.hex_70.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDChk
import Theorems.hex_3c.hex_05.Thm_PI_UnitaryDimensionFormula_idxDAd
import Theorems.hex_cb.hex_d9.Thm_PI_UnitaryDimensionFormula_idxDAlg
import Theorems.hex_75.hex_18.Thm_PI_UnitaryDimensionFormula_idxDInt
import Theorems.hex_84.hex_6a.Thm_PI_UnitaryDimensionFormula_idxDJacE
import Theorems.hex_7d.hex_d3.Thm_PI_UnitaryDimensionFormula_idxDLevi
import Theorems.hex_3c.hex_7e.Thm_PI_UnitaryDimensionFormula_idxDMat_of
import Theorems.hex_c9.hex_a7.Thm_PI_UnitaryDimensionFormula_idxDSig
import Theorems.hex_e7.hex_e2.Thm_PI_UnitaryDimensionFormula_idxSurj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryDimensionFormula
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (hFr : IdxDFrame) : IdxSurj :=
  idxSurj_of idxDAlg idxDAd idxDInt idxDSig hFr (idxDMat_of idxDJacE) idxDLevi
end PI.UnitaryDimensionFormula
