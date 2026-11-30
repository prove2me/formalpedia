-- Prove2me | solution 1 for WlocSk.HM.Grp.range_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:57:45.485635+00:00
-- url     : https://prove2.me/submissions/72abf3e6-1958-4cae-8a64-f3cce5e27ced

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Theorems.hex_69.hex_a1.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_range_val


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
open WlocSk.HM.Grp
variable {k r : ℕ} {U : Set (Mx k r)} {h : ClSub U}
namespace WlocSk.HM.Grp
theorem _root_.solution : Set.range (val : Grp U h → Mx k r) = U := Subtype.range_val
end WlocSk.HM.Grp
