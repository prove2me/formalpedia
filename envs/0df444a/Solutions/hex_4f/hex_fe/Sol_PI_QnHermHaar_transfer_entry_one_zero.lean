-- Prove2me | solution 1 for PI.QnHermHaar.transfer_entry_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:43:43.547768+00:00
-- url     : https://prove2.me/submissions/b3a8b233-cb36-4ce1-ab50-98408ff7e8e0

import Definitions.hex_a0.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_SumFourCommVersion
import Definitions.hex_ca.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_GeneralSecondMinorExpansion
import Theorems.hex_a5.hex_a9.Thm_PI_QnHermHaar_chatAa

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
open PI PI.QnHermHaar
open Formalism.REAL Formalism.FourierDecayAlt.Q
namespace PI.QnHermHaar
theorem _root_.solution {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (E : Fin m → Fin m → A) (Y Yb : Fin m → A)
    (x xb : Fin m → ℂ) (u : ℂ) :
    tA E Y Yb x xb u 1 0 = -∑ p, Y p * chatA E u (Pi.single p 1) xb := by
  show -∑ i : Fin m, ∑ j : Fin m,
      ((-1 : ℂ) ^ ((i : ℕ) + (j : ℕ)) * xb i) • (Y j * qminor E (skip1 i) (skip1 j) u) = _
  simp only [chatAa, Finset.mul_sum, mul_smul_comm]
  exact congrArg Neg.neg Finset.sum_comm
end PI.QnHermHaar
