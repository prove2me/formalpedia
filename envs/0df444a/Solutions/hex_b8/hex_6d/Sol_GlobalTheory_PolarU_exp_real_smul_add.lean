-- Prove2me | solution 1 for GlobalTheory.PolarU.exp_real_smul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:24:56.245498+00:00
-- url     : https://prove2.me/submissions/460753ee-c906-46c1-8f62-4bc45270684f

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_51.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KroneckerTransposeMulVecVecM
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpAddSmulDuhamel
import Definitions.hex_c5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralExpOneSubTwoMulSmul
import Definitions.hex_c1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
namespace GlobalTheory.PolarU
theorem _root_.solution {p q : ℕ} (Y : Mat p q) (u v : ℝ) :
    NormedSpace.exp ((u + v) • Y) = NormedSpace.exp (u • Y) * NormedSpace.exp (v • Y) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left u).smul_right v)
end GlobalTheory.PolarU
