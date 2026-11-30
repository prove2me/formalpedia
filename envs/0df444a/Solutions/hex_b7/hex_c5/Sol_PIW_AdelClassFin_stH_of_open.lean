-- Prove2me | solution 1 for PIW.AdelClassFin.stH_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T12:17:29.651805+00:00
-- url     : https://prove2.me/submissions/024412eb-d5cd-436b-9745-b3bccd1f3dcc

import Definitions.hex_15.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSelfStar
import Definitions.hex_df.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HmkFactor
import Definitions.hex_3c.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_UnitsModSq
import Definitions.hex_2e.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_PartShortOf
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_PartSplitOfOne
import Definitions.hex_66.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSmulRight
import Definitions.hex_dd.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StHOfOpen
import Theorems.hex_4b.hex_d2.Thm_PIW_AdelClassFin_partIso_of
import Theorems.hex_24.hex_91.Thm_PIW_AdelClassFin_partMink
import Theorems.hex_e4.hex_b9.Thm_PIW_AdelClassFin_partShort_of
import Theorems.hex_59.hex_93.Thm_PIW_AdelClassFin_partSplit_of_one
import Theorems.hex_82.hex_b1.Thm_PIW_AdelClassFin_partUnits
import Theorems.hex_d2.hex_3d.Thm_PIW_AdelClassFin_stH_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PIW PIW.AdelClassFin
namespace PIW.AdelClassFin
theorem _root_.solution (hO : SpOne) (hI : IdealBoundAll) (h1 : SvMajE) (h2 : SvCodiff) (h3 : SvBasis) (h4 : SvGramDet)
    (h5 : SvReal) : StH :=
  stH_of_parts (partShort_of partMink h1 h2 h3 h4 h5) partUnits (partIso_of hI) (partSplit_of_one hO)
end PIW.AdelClassFin
