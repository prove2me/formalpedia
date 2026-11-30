-- Prove2me | solution 1 for PI.LocProdFormulaW.locProdFormula_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:06:51.488191+00:00
-- url     : https://prove2.me/submissions/d39997fb-2c3d-457c-9baf-c6e03ec9bab6

import Mathlib
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_LocProdFormula
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_98.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalProductFormula_LocProdFormulaOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LocProdFormulaW
namespace PI.LocProdFormulaW
theorem _root_.solution (h : PI.ProdFormulaE.ProdFormulaE) : PI.LocProdFormula := by
  intro F E _ _ _ _ _ h2 sig atP M hM x hx
  rw [((h F E sig h2 atP).1 M hM x hx).2, Rat.cast_abs]
end PI.LocProdFormulaW
