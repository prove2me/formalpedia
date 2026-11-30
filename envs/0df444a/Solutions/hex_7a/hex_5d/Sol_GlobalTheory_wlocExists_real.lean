-- Prove2me | solution 1 for GlobalTheory.wlocExists_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T14:33:53.167597+00:00
-- url     : https://prove2.me/submissions/e20d906f-9e77-46da-bcb7-08c73d0cacf2

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_63.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ScWlocExists
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WlocExistsReal
import Theorems.hex_e2.hex_44.Thm_Formalism_L2_SG_HCReprodM_hcReprodDSm
import Theorems.hex_6c.hex_eb.Thm_scWlocExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : WlocExists :=
  scWlocExists Formalism.L2.SG.HCReprodM.hcReprodDSm
end GlobalTheory
