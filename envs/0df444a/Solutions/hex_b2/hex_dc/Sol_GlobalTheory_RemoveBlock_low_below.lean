-- Prove2me | solution 1 for GlobalTheory.RemoveBlock.low_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:11:17.57063+00:00
-- url     : https://prove2.me/submissions/a073f136-febc-4297-99a9-8b44fbbc1bd2

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_1b.hex_f3.Thm_GlobalTheory_RemoveBlock_grid_eb
import Theorems.hex_63.hex_5b.Thm_GlobalTheory_RemoveBlock_grid_b_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
variable (D : D7) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m)
include hj
namespace GlobalTheory.RemoveBlock
theorem _root_.solution {l : ℕ} (h1 : j + 2 ≤ l) (h2 : l ≤ D.R.m) :
    -((grid D τ).b l : ℚ) + ((D.R.t : ℚ) + 3) / 2 ≤ -((grid D τ).e (j + 1) : ℚ) := by
  have := grid_eb D τ (l := j + 1) (by omega) (by omega)
  have := grid_b_le D τ (l := j + 2) (l' := l) (by omega) h1 h2
  linarith
end GlobalTheory.RemoveBlock
