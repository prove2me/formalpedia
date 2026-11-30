-- Prove2me | solution 1 for WlocSk.PtD.gr_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:07:34.927684+00:00
-- url     : https://prove2.me/submissions/b053b70a-cccf-48ed-804f-037b85653e0b

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
namespace WlocSk.PtD
theorem _root_.solution : IsClosed (Gr k r) := by
  have : Gr k r = (fun g : Mat k r => gᴴ * Hpk k r * g) ⁻¹' {Hpk k r} := rfl
  rw [this]
  exact isClosed_singleton.preimage
    (((continuous_id.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul continuous_id)
end WlocSk.PtD
