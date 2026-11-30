-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.sum_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:12.207428+00:00
-- url     : https://prove2.me/submissions/8d48037a-c565-45e0-a394-2f1f63e568c3

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_0e.hex_28.Thm_GlobalTheory_FlagCurveCore_sum_fin_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution {j : ℕ} (hj : j < N) : ∑ b : Fin N, (if (b : ℕ) < j then 1 else 0 : ℝ) = j := by
  have := sum_fin_ite (N := N) (fun b => b < j) 0 j (fun b => by omega)
  exact_mod_cast this
end GlobalTheory.FlagCurveCore
