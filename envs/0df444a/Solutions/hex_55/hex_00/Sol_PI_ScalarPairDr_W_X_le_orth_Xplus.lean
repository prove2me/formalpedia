-- Prove2me | solution 1 for PI.ScalarPairDr.W.X_le_orth_Xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:39:57.840817+00:00
-- url     : https://prove2.me/submissions/6862299d-d4f6-4d77-9f13-df61a1360291

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_b1.hex_f4.Thm_PI_ScalarPairDr_W_mem_orth_Xplus
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap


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
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.ScalarPairDr.W
theorem _root_.solution (F : FlagG S r T) : F.X ≤ orth S F.Xplus := by
  rw [FlagG.X, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, mem_orth_Xplus]
  exact ⟨fun a' => F.e_iso a' a, by rw [hT_swap, F.z_orth a, star_zero]⟩
end PI.ScalarPairDr.W
