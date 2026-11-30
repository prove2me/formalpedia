-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.mul_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:26:25.874006+00:00
-- url     : https://prove2.me/submissions/43e2aeb8-cca3-45ca-bddb-13073a49d507

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_ae.hex_87.Thm_PI_HwFix_UnitaryGroupMassFormula_Ge_mono
import Theorems.hex_b2.hex_03.Thm_PI_HwFix_UnitaryGroupMassFormula_Ge_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution (w : σ → ℕ) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) {A B : MvPolynomial σ K} {a b : ℕ}
    (hA : A ∈ Ge w a) (hB : B ∈ Ge w b) (hA' : φ A - A ∈ Ge w (a + 1)) (hB' : φ B - B ∈ Ge w (b + 1)) :
    φ (A * B) - A * B ∈ Ge w (a + b + 1) := by
  have e : φ (A * B) - A * B = (φ A - A) * (φ B - B) + (φ A - A) * B + A * (φ B - B) := by
    rw [map_mul]; ring
  rw [e]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Ge_mono (by omega) (Ge_mul hA' hB')
  · exact Ge_mono (by omega) (Ge_mul hA' hB)
  · exact Ge_mono (by omega) (Ge_mul hA hB')
end PI.HwFix.UnitaryGroupMassFormula
