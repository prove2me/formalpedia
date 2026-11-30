-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.regroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:18.04199+00:00
-- url     : https://prove2.me/submissions/cc68c325-4ca2-4f1b-a16a-065579e95fc7

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Theorems.hex_36.hex_e2.Thm_PI_UnitaryGroupMassFormula_GsFr_mv_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (M : B.Mat k r) (A C : Fin (r + 1) → ℂ) (U' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (f : Fin (r + 1) → Fin (2 * r + k + 1) → ℂ) (h : ∀ c, ∑ b, U' c b * A b = C c) :
    ∑ b, A b • (M *ᵥ ∑ c, U' c b • f c) = M *ᵥ ∑ c, C c • f c := by
  calc ∑ b, A b • (M *ᵥ ∑ c, U' c b • f c) = ∑ b, ∑ c, (U' c b * A b) • (M *ᵥ f c) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mv_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mulVec_smul, smul_smul, mul_comm (A b) (U' c b)]
    _ = ∑ c, ∑ b, (U' c b * A b) • (M *ᵥ f c) := Finset.sum_comm
    _ = ∑ c, C c • (M *ᵥ f c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_smul, h c]
    _ = M *ᵥ ∑ c, C c • f c := by
        rw [mv_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mulVec_smul]
end PI.UnitaryGroupMassFormula.GsFr
