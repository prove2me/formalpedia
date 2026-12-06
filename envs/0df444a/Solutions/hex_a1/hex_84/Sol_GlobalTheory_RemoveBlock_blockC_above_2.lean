-- Prove2me | solution 2 for GlobalTheory.RemoveBlock.blockC_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:57.923675+00:00
-- url     : https://prove2.me/submissions/0680b8f3-455d-44e8-90f6-3a8e582580b2

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_RemoveBlock_grid_blockC
import Theorems.hex_ad.hex_28.Thm_GlobalTheory_RemoveBlock_cloud_above
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud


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
theorem _root_.solution {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ D.R.m) {x : ℚ} (hx : x ∈ (grid D τ).blockC l) :
    -((grid D τ).e (j + 1) : ℚ) + ((D.R.t : ℚ) + 3) / 2 < x := by
  have := grid_blockC D τ h1 h2 hx
  have := cloud_above D τ hj (x := (grid D τ).v 2) (GridData.mem_cloud.2 ⟨2, le_rfl, by
    have := D.R.m_add_three_le_k; show 2 ≤ D.R.k; omega, rfl⟩)
  have : (0 : ℚ) ≤ 2 * (bigN D : ℚ) ^ 3 + sLen D := by positivity
  linarith
end GlobalTheory.RemoveBlock
