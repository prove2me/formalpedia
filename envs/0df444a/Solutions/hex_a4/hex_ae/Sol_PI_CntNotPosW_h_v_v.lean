-- Prove2me | solution 1 for PI.CntNotPosW.h_v_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:56.318518+00:00
-- url     : https://prove2.me/submissions/96104b3a-47db-4617-9fa4-8666dd7c6b70

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Theorems.hex_d2.hex_f8.Thm_PI_CntNotPosW_hl_sub
import Theorems.hex_1f.hex_2a.Thm_PI_CntNotPosW_hr_sub
import Theorems.hex_0a.hex_c9.Thm_PI_CntNotPosW_h_e_ed
import Theorems.hex_e4.hex_e2.Thm_PI_CntNotPosW_h_ed_e
import Theorems.hex_b9.hex_8c.Thm_PI_CntNotPosW_h_ed_ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
variable (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E))
namespace PI.CntNotPosW
theorem _root_.solution (hP : (Pm F F').det ≠ 0) (a b : Fin r) :
    S.hT (vv F F' a) (vv F F' b) = if a = b then -2 else 0 := by
  unfold vv
  rw [hl_sub, hr_sub, hr_sub, F.e_iso, h_e_ed F F' hP, h_ed_e F F' hP, h_ed_ed]
  split_ifs <;> ring
end PI.CntNotPosW
