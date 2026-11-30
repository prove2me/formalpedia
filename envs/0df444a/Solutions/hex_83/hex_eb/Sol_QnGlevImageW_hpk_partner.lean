-- Prove2me | solution 1 for QnGlevImageW.hpk_partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:56.142125+00:00
-- url     : https://prove2.me/submissions/29693fd5-2e43-4fcc-8130-2f5230541be8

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
theorem _root_.solution (k i r' : ℕ) (X p : Fin (2 * (i + r') + k + 1)) (hXv : X.val = 2 * (i + r') + k - p.val)
    (hp : ¬(i ≤ p.val ∧ p.val < 2 * r' + k + 1 + i)) (y : Fin (2 * (i + r') + k + 1)) :
    Hpk k (i + r') X y = if y = p then 1 else 0 := by
  have hX := X.isLt
  have hy := y.isLt
  have hp' := p.isLt
  unfold Hpk
  simp only [Fin.ext_iff]
  ((split_ifs <;> first | rfl | (exfalso; omega)))
end QnGlevImageW
