-- Prove2me | solution 1 for WlocSk.PtD.opn_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:11:45.696129+00:00
-- url     : https://prove2.me/submissions/7264c773-42f5-4338-a161-c719ec98fde3

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Theorems.hex_64.hex_9e.Thm_WlocSk_PtD_opn_nonneg
import Theorems.hex_4b.hex_01.Thm_WlocSk_PtD_opn_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) : 0 < opn g := by
  rcases (opn_nonneg g).lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 : opn (1 : Mat k r) ≤ opn g * opn g⁻¹ := by
      rw [← Matrix.mul_nonsing_inv _ (gr_isUnit hg)]; exact opn_mul _ _
    rw [← h, zero_mul] at h1
    have h2 : opn (1 : Mat k r) = 1 := by
      unfold opn; rw [map_one]; exact norm_one
    linarith
end WlocSk.PtD
