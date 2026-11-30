-- Prove2me | solution 1 for WlocSk.PtD.ae_gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:00:19.643098+00:00
-- url     : https://prove2.me/submissions/a7057c29-2c1b-485d-acd9-33eaf73324b6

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
attribute [local instance] WlocSk.PtD.instAlgCLM
attribute [local instance] WlocSk.PtD.instModCLM
namespace WlocSk.PtD
theorem _root_.solution {μ : Measure (Mt k r)} (hconc : μ {x | Matrix.of x ∉ Gr k r} = 0) :
    ∀ᵐ x ∂μ, Matrix.of x ∈ Gr k r :=
  ae_iff.mpr hconc
end WlocSk.PtD
