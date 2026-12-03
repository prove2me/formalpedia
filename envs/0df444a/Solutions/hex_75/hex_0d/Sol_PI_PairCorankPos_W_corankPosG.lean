-- Prove2me | solution 1 for PI.PairCorankPos.W.corankPosG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:14.244629+00:00
-- url     : https://prove2.me/submissions/917f9e74-3dd8-4c15-b1d7-37f09302edaa

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_26.hex_9f.Def_Lemmata_GeneralBFactLeftAlt_Imports
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Theorems.hex_68.hex_3a.Thm_PI_PairCorankPos_W_finrank_orth_add_le
import Theorems.hex_1c.hex_9f.Thm_PI_PairCorankPos_W_frame_mem_UUE
import Theorems.hex_5d.hex_0e.Thm_PI_PairCorankPos_W_Th_le_Hp
import Theorems.hex_e6.hex_21.Thm_PI_PairCorankPos_W_linIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.PairCorankPos.W
theorem _root_.solution : PI.PairCorankPos.CorankPosG := by
  intro E _ _ _ S r k hdim Λ hΛ T T' F F' F'' β hL hL' hG
  have hu := linIndep F.fl F'.fl hG
  have h1 := finrank_orth_add_le S _ hu (UUE Λ F F') (frame_mem_UUE Λ hΛ F F' hL hL')
  rw [Fintype.card_sum, Fintype.card_fin] at h1
  have h2 : finrank E (Th Λ F F' F'' β) ≤ finrank E (Hp Λ F F') :=
    Submodule.finrank_mono (Th_le_Hp Λ F F' F'' β)
  have h3 : finrank E (Hp Λ F F') = finrank E (orth S (UUE Λ F F')) := rfl
  show 1 ≤ k - finrank E (Th Λ F F' F'' β)
  omega
end PI.PairCorankPos.W
