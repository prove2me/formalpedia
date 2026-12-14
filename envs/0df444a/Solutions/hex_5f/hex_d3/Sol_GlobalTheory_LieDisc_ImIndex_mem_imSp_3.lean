-- Prove2me | solution 3 for GlobalTheory.LieDisc.ImIndex.mem_imSp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:22.429079+00:00
-- url     : https://prove2.me/submissions/e9405b3c-3733-4f46-9062-d2a16e4da2e5

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
noncomputable section
open GlobalTheory GlobalTheory.LieDisc GlobalTheory.LieDisc.ImIndex
open NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution {a : E} : a ∈ imSp E ↔ cc a = -a := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
