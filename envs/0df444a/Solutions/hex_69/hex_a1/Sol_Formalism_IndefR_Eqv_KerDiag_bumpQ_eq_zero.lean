-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.bumpQ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:07:07.765767+00:00
-- url     : https://prove2.me/submissions/1da33619-6a89-47e2-be2a-73f466545503

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Theorems.hex_0c.hex_84.Thm_Formalism_IndefR_Eqv_KerDiag_entry_sq_le_qdist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution {r : ℝ} (hr : 0 < r) {m : Matrix (Fin n) (Fin n) ℂ} (hm : r ≤ ‖m - 1‖) : bumpQ r m = 0 := by
  unfold bumpQ
  apply Real.smoothTransition.zero_of_nonpos
  have : r ^ 2 ≤ qdist m := by

    by_contra hlt
    push Not at hlt
    have hall : ∀ i j, ‖(m - 1) i j‖ < r := fun i j => by
      have h := entry_sq_le_qdist m i j
      rw [Matrix.sub_apply]
      nlinarith [norm_nonneg (m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j)]
    exact absurd (Matrix.norm_lt_iff hr |>.2 hall) (not_lt.2 hm)
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  linarith
end Formalism.IndefR.Eqv.KerDiag
