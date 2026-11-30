-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.N_Xsp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:43:05.387493+00:00
-- url     : https://prove2.me/submissions/b2d1fb51-0c14-451a-a2a5-fc38f3778fbe

import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Theorems.hex_60.hex_09.Thm_PI_UnitaryGroupMassFormula_GsFr_mem_Xsp_iff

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
theorem _root_.solution {n : B.Mat k r} (hn : n ∈ Nset k r) {v : Fin (2 * r + k + 1) → ℂ} (hv : v ∈ Xsp k r) :
    n *ᵥ v ∈ Xsp k r := by
  rw [mem_Xsp_iff] at hv ⊢
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : r ≤ j.val
  · rw [hv j hj, mul_zero]
  · push_neg at hj
    have h1 := hn.2.1 ⟨j.val, hj⟩ i (by simp only; omega)
    have hjeq : eI k r ⟨j.val, hj⟩ = j := by ext; rfl
    rw [hjeq] at h1
    rw [h1, if_neg (by intro h; rw [h] at hi; omega), zero_mul]
end PI.UnitaryGroupMassFormula.GsFr
