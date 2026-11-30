-- Prove2me | solution 1 for WlocSk.UnitaryRepLocal.hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:01.661353+00:00
-- url     : https://prove2.me/submissions/aa5f6f3c-217d-4171-823c-3383f0f55296

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_12.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_RepresentationUnitary
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq
import Theorems.hex_07.hex_67.Thm_WlocSk_UnitaryGroupBasics_hpk_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open WlocSk WlocSk.UnitaryRepLocal
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.UnitaryRepLocal
theorem _root_.solution : Hpk k r * Hpk k r = 1 := WlocSk.UnitaryGroupBasics.hpk_sq
end WlocSk.UnitaryRepLocal
