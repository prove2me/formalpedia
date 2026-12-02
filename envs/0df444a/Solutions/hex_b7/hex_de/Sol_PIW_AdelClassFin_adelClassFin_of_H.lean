-- Prove2me | solution 1 for PIW.AdelClassFin.adelClassFin_of_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:03.089146+00:00
-- url     : https://prove2.me/submissions/e24b285d-7995-4754-a100-6d31e72933b0

import Mathlib
import Definitions.hex_8a.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_IsImgTrans
import Definitions.hex_ea.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_KsetMulVecMem
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_dd.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StHOfOpen
import Definitions.hex_1e.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_Partial
import Theorems.hex_0d.hex_9d.Thm_PIW_AdelClassFin_stKFin
import Theorems.hex_86.hex_bd.Thm_PIW_AdelClassFin_stCong
import Theorems.hex_bd.hex_36.Thm_PIW_AdelClassFin_stDict
import Theorems.hex_9d.hex_a9.Thm_PIW_AdelClassFin_stGenusOf
import Theorems.hex_bb.hex_10.Thm_PIW_AdelClassFin_stTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.AdelClassFin
namespace PIW.AdelClassFin
theorem _root_.solution (h : StH) : PI.AdelClassFin.AdelClassFin :=
  stTop stCong stKFin (stGenusOf stDict h)
end PIW.AdelClassFin
