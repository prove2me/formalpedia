-- Prove2me | solution 1 for PI.AlgValsFin.W.algValsFin_of_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:22:34.991803+00:00
-- url     : https://prove2.me/submissions/44376c94-0f31-496a-bccf-f8acd5cde44f

import Definitions.hex_0b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_OrdFEqOfClassOf
import Definitions.hex_da.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_FinprodNormEmbedding
import Definitions.hex_ab.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_EvFLocalIdeleSelf
import Definitions.hex_2e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_FactorOne
import Definitions.hex_9b.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_IsIntegralOfMemCompo
import Definitions.hex_21.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_AlgValsFinOfTors
import Theorems.hex_c6.hex_85.Thm_PI_AlgValsFin_W_assemble
import Theorems.hex_d4.hex_cc.Thm_PI_AlgValsFin_W_classPow
import Theorems.hex_48.hex_b7.Thm_PI_AlgValsFin_W_classSame
import Theorems.hex_7f.hex_05.Thm_PI_AlgValsFin_W_decomp
import Theorems.hex_e6.hex_52.Thm_PI_AlgValsFin_W_keyIdOf
import Theorems.hex_7c.hex_97.Thm_PI_AlgValsFin_W_locVal
import Theorems.hex_38.hex_ee.Thm_PI_AlgValsFin_W_prodNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AlgValsFin PI.AlgValsFin.W
namespace PI.AlgValsFin.W
theorem _root_.solution (L : Type) [Field L] [NumberField L] (hT : TorsUnits L) : AlgValsFin L :=
  assemble hT (keyIdOf decomp locVal prodNorm) classPow classSame
end PI.AlgValsFin.W
