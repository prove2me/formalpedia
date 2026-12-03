-- Prove2me | solution 1 for polynomial_model_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:15.293161+00:00
-- url     : https://prove2.me/submissions/4f4fb1ef-ca34-4d7b-9b4f-81c6dcd2b673

import Definitions.hex_93.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_Assembly
import Definitions.hex_c9.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_PolyExt
import Definitions.hex_67.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_TorusEigenvalueFormula
import Definitions.hex_82.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_ModelMap
import Definitions.hex_8c.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialModelIsometry_DetSplit
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ModelIso
import Theorems.hex_96.hex_fa.Thm_modelIso_of
import Theorems.hex_81.hex_c3.Thm_highest_weight_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (hp : PI.PolyCoef) (hu : PI.UnitaryDense) : PI.ModelIso :=
  modelIso_of hp hu highest_weight_irreducible
