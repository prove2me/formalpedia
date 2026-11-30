-- Prove2me | solution 1 for WlocSk.PtD.opn_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:36:22.479133+00:00
-- url     : https://prove2.me/submissions/59698fae-6b98-4393-b0f2-ed510edd94c2

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Theorems.hex_53.hex_56.Thm_WlocSk_PtD_gr_inv_eq
import Theorems.hex_64.hex_9e.Thm_WlocSk_PtD_opn_nonneg
import Theorems.hex_4b.hex_01.Thm_WlocSk_PtD_opn_mul
import Theorems.hex_4e.hex_cd.Thm_WlocSk_PtD_opn_conjTranspose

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
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) :
    opn g⁻¹ ≤ opn (Hpk k r) * opn (Hpk k r) * opn g := by
  rw [gr_inv_eq hg]
  calc opn (Hpk k r * gᴴ * Hpk k r) ≤ opn (Hpk k r * gᴴ) * opn (Hpk k r) := opn_mul _ _
    _ ≤ opn (Hpk k r) * opn gᴴ * opn (Hpk k r) :=
        mul_le_mul_of_nonneg_right (opn_mul _ _) (opn_nonneg _)
    _ = opn (Hpk k r) * opn (Hpk k r) * opn g := by rw [opn_conjTranspose]; ring
end WlocSk.PtD
