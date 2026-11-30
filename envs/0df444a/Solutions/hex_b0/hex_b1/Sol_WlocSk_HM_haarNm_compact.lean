-- Prove2me | solution 1 for WlocSk.HM.haarNm_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:24.648547+00:00
-- url     : https://prove2.me/submissions/5076bf70-d007-415f-a25b-8691cec57dbb

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (K : Set (Mt k r)) (hK : IsCompact K) : haarNm k r K < ⊤ := hmeas_compact _ _ K hK
end WlocSk.HM
