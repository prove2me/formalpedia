-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.adjugate_last_entry_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:33:27.506236+00:00
-- url     : https://prove2.me/submissions/6536fdf2-a283-4694-a4d1-64bc75ee8bf9

import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum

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
theorem _root_.solution {U' W' Zt Z Vm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hW : U'.adjugate = W')
    (hW' : W' ∈ C2.UTset (r + 1)) (hadj : Zt.adjugate = U'.adjugate * (Z.adjugate * Vmᴴ)) (a : Fin (r + 1)) :
    Zt.adjugate (Fin.last r) a = ∑ e, Z.adjugate (Fin.last r) e * star (Vm a e) := by
  rw [hadj, hW, Matrix.mul_apply, Finset.sum_eq_single (Fin.last r)]
  · rw [hW'.2, one_mul, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
  · intro e _ he
    rw [hW'.1 _ _ (lt_of_le_of_ne (Fin.le_last e) he), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end PI.UnitaryGroupMassFormula.GsFr
