-- Prove2me | solution 1 for GlobalTheory.St.mExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:40.817627+00:00
-- url     : https://prove2.me/submissions/e9005017-2284-4821-8c1e-6a33c8af0212

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_35.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MultiplicityGExists
import Definitions.hex_94.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MExistsCut
import Definitions.hex_ef.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MeasWCore
import Definitions.hex_15.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MeasInfXfer
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MExistsHolds
import Theorems.hex_9d.hex_e5.Thm_Formalism_L2_SG_Pf_mExists_of_cuts
import Theorems.hex_1f.hex_f2.Thm_infinite_measure_transfer
import Theorems.hex_b2.hex_17.Thm_weil_measure_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open GlobalTheory GlobalTheory.St
namespace GlobalTheory.St
theorem _root_.solution : ∀ D : D7, MExists D :=
  fun D => Formalism.L2.SG.Pf.mExists_of_cuts D weil_measure_compat infinite_measure_transfer
end GlobalTheory.St
