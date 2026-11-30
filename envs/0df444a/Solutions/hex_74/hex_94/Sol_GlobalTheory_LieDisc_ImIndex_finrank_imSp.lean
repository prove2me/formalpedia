-- Prove2me | solution 1 for GlobalTheory.LieDisc.ImIndex.finrank_imSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:48.592705+00:00
-- url     : https://prove2.me/submissions/11e73775-3e9a-4ca3-8641-1e98eda72e45

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndex
import Theorems.hex_5b.hex_3c.Thm_GlobalTheory_LieDisc_ImIndex_range_dm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
namespace GlobalTheory.LieDisc.ImIndex
theorem _root_.solution : Module.finrank ℚ (imSp E) = fdeg E := by
  have h := LinearMap.finrank_range_add_finrank_ker (dm E)
  rw [range_dm, (kerEquiv E).finrank_eq] at h
  have h1 := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
  have h2 : Module.finrank (maximalRealSubfield E) E = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two _ _
  unfold fdeg
  rw [← h1, h2] at h ⊢
  omega
end GlobalTheory.LieDisc.ImIndex
