-- Prove2me | solution 1 for GlobalTheory.LieDisc.HAdjAlg.map_one_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:30.800838+00:00
-- url     : https://prove2.me/submissions/0fa58028-c5c9-42e3-98c7-807462e191c7

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_14.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc GlobalTheory.LieDisc.HAdjAlg
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LieDisc.HAdjAlg
theorem _root_.solution : (1 : Matrix (Fin r) (Fin r) E).map cc = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h, cc]
end GlobalTheory.LieDisc.HAdjAlg
