-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.indexGe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:35.752529+00:00
-- url     : https://prove2.me/submissions/cecb2bfd-a3cf-4134-b7af-784d796a6896

import Mathlib
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
import Definitions.hex_59.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAUni
import Definitions.hex_7b.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxKHom
import Definitions.hex_70.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDChk
import Definitions.hex_30.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrameAsm
import Definitions.hex_f2.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGeFull
import Theorems.hex_4f.hex_b4.Thm_PI_UnitaryDimensionFormula_idxDFrame
import Theorems.hex_92.hex_5b.Thm_PI_UnitaryDimensionFormula_idxHom
import Theorems.hex_64.hex_5c.Thm_PI_UnitaryDimensionFormula_idxSurj_of_frame
import Theorems.hex_56.hex_92.Thm_PI_UnitaryDimensionFormula_indexGe_of
import Theorems.hex_14.hex_b8.Thm_PI_UnitaryDimensionFormula_uniSub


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
theorem _root_.solution : IndexGe := indexGe_of uniSub idxHom (idxSurj_of_frame idxDFrame)
end PI.UnitaryDimensionFormula
