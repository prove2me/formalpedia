-- Prove2me | solution 1 for GlobalTheory.LieDisc.ImIndex.range_dm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:52.827579+00:00
-- url     : https://prove2.me/submissions/2ae5a268-10a8-4e21-ab6b-fa073696e366

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLatticeScalingIndex
import Theorems.hex_5f.hex_d3.Thm_GlobalTheory_LieDisc_ImIndex_mem_imSp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_LieDisc_cc_cc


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
theorem _root_.solution : LinearMap.range (dm E) = imSp E := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change cc (x - cc x) = -(x - cc x)
    rw [show cc (x - cc x) = cc x - cc (cc x) by simp [cc], cc_cc]; ring
  · intro hy
    refine ⟨(1 / 2 : ℚ) • y, ?_⟩
    change (1 / 2 : ℚ) • y - cc ((1 / 2 : ℚ) • y) = y
    rw [show cc ((1 / 2 : ℚ) • y) = (1 / 2 : ℚ) • cc y from map_rat_smul _ _ _, (mem_imSp).1 hy,
      smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num
end GlobalTheory.LieDisc.ImIndex
