-- Prove2me | solution 2 for WlocSk.HM.haarNm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:32.415483+00:00
-- url     : https://prove2.me/submissions/5dcadf2c-a249-4ebd-97ea-4e5950991760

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
theorem solution : haarNm k r = (Measure.haar : Measure (Grp (Nset k r : Set (Mx k r)) n_clsub)).map Grp.vt := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
