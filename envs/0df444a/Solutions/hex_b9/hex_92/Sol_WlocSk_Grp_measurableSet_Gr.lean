-- Prove2me | solution 1 for WlocSk.Grp.measurableSet_Gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:50.996171+00:00
-- url     : https://prove2.me/submissions/f4802ab6-83f0-4d5a-b05b-e44c914d1c4b

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_2c.hex_1f.Thm_WlocSk_Grp_isClosed_Gr
import Theorems.hex_8b.hex_76.Thm_WlocSk_Grp_continuous_of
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
namespace WlocSk.Grp
theorem _root_.solution : MeasurableSet {x : Formalism.QuantumDeterminants.Mt k r | Matrix.of x ∈ Gr k r} :=
  (isClosed_Gr.preimage continuous_of).measurableSet
end WlocSk.Grp
