-- Prove2me | solution 1 for QnGlevImageW.sum_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:53.774546+00:00
-- url     : https://prove2.me/submissions/025f0a24-91e1-435d-b213-244fcfb4c6d5

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open QnGlevImageW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
namespace QnGlevImageW
theorem _root_.solution (k i r' : ℕ) (f : Fin (2 * (i + r') + k + 1) → ℂ)
    (hf : ∀ x : Fin (2 * (i + r') + k + 1), ¬(i ≤ x.val ∧ x.val < 2 * r' + k + 1 + i) → f x = 0) :
    ∑ x, f x = ∑ x' : Fin (2 * r' + k + 1), f (levPos k i r' x') := by
  symm
  refine Finset.sum_bij_ne_zero (fun x' _ _ => levPos k i r' x') (fun _ _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ _ => rfl)
  · intro a _ _ b _ _ h
    simp only [levPos, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro y _ hy
    have hin : i ≤ y.val ∧ y.val < 2 * r' + k + 1 + i := by
      by_contra h
      exact hy (hf y h)
    have hy' : levPos k i r' ⟨y.val - i, by omega⟩ = y := Fin.ext (by simp only [levPos]; omega)
    exact ⟨⟨y.val - i, by omega⟩, Finset.mem_univ _, by rw [hy']; exact hy, hy'⟩
end QnGlevImageW
