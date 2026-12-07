-- Prove2me | solution 1 for GlobalTheory.ThK.SplitInv.TrivQuot.rStable_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:14.419134+00:00
-- url     : https://prove2.me/submissions/0f4c9c4e-6230-4e99-860a-b0845ba1a201

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
import Theorems.hex_83.hex_74.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rtL_apply
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]
namespace GlobalTheory.ThK.SplitInv.TrivQuot
theorem _root_.solution {G₀ : Subgroup H} {A B : Submodule ℂ (H → ℂ)} (hA : RStable G₀ A) (hB : RStable G₀ B) :
    RStable G₀ (A ⊔ B) := by
  intro φ hφ k hk
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hφ
  rw [← rtL_apply, map_add]
  exact Submodule.add_mem_sup (hA a ha k hk) (hB b hb k hk)
end GlobalTheory.ThK.SplitInv.TrivQuot
