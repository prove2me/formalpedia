-- Prove2me | solution 1 for GlobalTheory.ExpChartExpanding.norm_sum_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:46:13.117+00:00
-- url     : https://prove2.me/submissions/a3b815af-d6a7-4bba-8716-15d33fc2bf25

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
namespace GlobalTheory.ExpChartExpanding
theorem _root_.solution {m : ℕ} (E : Fin m → A) (d : Fin m → ℝ) (hE : ∀ i, ‖E i‖ ≤ 1) :
    ‖∑ i, d i • E i‖ ≤ ∑ i, |d i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [abs_nonneg (d i), hE i]
end GlobalTheory.ExpChartExpanding
