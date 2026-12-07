-- Prove2me | solution 2 for WlocSk.Grp.continuous_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:52:41.962011+00:00
-- url     : https://prove2.me/submissions/6f4daa89-c111-4fbf-b3f1-1e2fdcf8e346

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
open WlocSk.Grp
variable {k r : ℕ}
theorem solution : Continuous (fun x : Formalism.QuantumDeterminants.Mt k r => (Matrix.of x : Mat k r)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
