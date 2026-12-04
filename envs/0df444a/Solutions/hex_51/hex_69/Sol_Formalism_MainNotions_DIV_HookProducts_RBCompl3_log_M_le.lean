-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.log_M_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:49.337335+00:00
-- url     : https://prove2.me/submissions/8fed1e0c-447e-4b31-bf31-b7630503a30d

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution (L : Scale) : Real.log (6 * L.x ^ 6 * L.b) ≤ 5 + 6 * (L.L / L.eps) + L.L := by
  have hx0 : 0 < L.x := by linarith [L.one_lt_alt]
  have hb : L.b = Real.exp L.L := rfl
  rw [Real.log_mul (by positivity) (by rw [hb]; positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, hb, Real.log_exp]
  have h6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have hlx : Real.log L.x ≤ L.x ^ L.eps / L.eps := Real.log_le_rpow_div hx0.le L.eps_pos
  have hL : L.L = L.x ^ L.eps := rfl
  rw [← hL] at hlx
  push_cast
  linarith
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
