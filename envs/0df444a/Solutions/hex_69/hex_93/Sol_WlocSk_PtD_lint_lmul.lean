-- Prove2me | solution 1 for WlocSk.PtD.lint_lmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:02:59.086054+00:00
-- url     : https://prove2.me/submissions/518bdbae-d9bb-4616-bae3-da82d18136bb

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
theorem _root_.solution {μ : Measure (Mt k r)} {y : Mat k r} (hy : y ∈ Gr k r)
    (hinv : μ.map (lmulM y) = μ) (F : Mt k r → ℝ≥0∞) :
    ∫⁻ t, F (lmulM y t) ∂μ = ∫⁻ t, F t ∂μ := by
  have h := lintegral_map_equiv F (lmulH hy).toMeasurableEquiv (μ := μ)
  have e : μ.map (lmulH hy).toMeasurableEquiv = μ.map (lmulM y) := rfl
  rw [e, hinv] at h
  exact h.symm
end WlocSk.PtD
