-- Prove2me | solution 1 for WlocSk.HM.nilradical_weight_upper_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:27:28.881016+00:00
-- url     : https://prove2.me/submissions/a3e58ec8-883e-456a-9746-96cd5e83c990

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_46.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalUnimodularConjInvariant
import Theorems.hex_d2.hex_0a.Thm_WlocSk_HM_wt_eq
import Theorems.hex_2f.hex_0f.Thm_WlocSk_NB_nset_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal Pointwise
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution : NWtUpper := by
  intro k r m hm i j hw
  have h := NB.nset_upper hm i j (by rw [← wt_eq, ← wt_eq]; omega)
  rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_zero] at h
  exact h
end WlocSk.HM
