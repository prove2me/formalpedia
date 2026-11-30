-- Prove2me | solution 1 for sz_constant_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:13.280506+00:00
-- url     : https://prove2.me/submissions/efc97983-f5eb-4b26-abc8-aadc93a4b3bf

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_27.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_SzCtOf
import Definitions.hex_b9.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_FirstCoordinateLeThreeScale
import Definitions.hex_81.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_SizeFacts
import Definitions.hex_87.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_Places
import Definitions.hex_44.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzConstantTerm
import Theorems.hex_cf.hex_6f.Thm_PI_SzCt_UnitaryGroupMassFormula_placeFacts
import Theorems.hex_f4.hex_9d.Thm_PI_SzCt_UnitaryGroupMassFormula_rowA
import Theorems.hex_5b.hex_19.Thm_PI_SzCt_UnitaryGroupMassFormula_rowB
import Theorems.hex_12.hex_cf.Thm_PI_SzCt_UnitaryGroupMassFormula_rowC
import Theorems.hex_13.hex_28.Thm_PI_SzCt_UnitaryGroupMassFormula_sizeFacts
import Theorems.hex_e1.hex_3b.Thm_PI_SzCt_UnitaryGroupMassFormula_szCt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SzCt.SzCt :=
  PI.SzCt.UnitaryGroupMassFormula.szCt_of PI.SzCt.UnitaryGroupMassFormula.rowA PI.SzCt.UnitaryGroupMassFormula.rowB PI.SzCt.UnitaryGroupMassFormula.rowC
    PI.SzCt.UnitaryGroupMassFormula.sizeFacts PI.SzCt.UnitaryGroupMassFormula.placeFacts
