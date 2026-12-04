-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_logOm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:48.691488+00:00
-- url     : https://prove2.me/submissions/7669692a-4088-44cd-8242-e60962c94067

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Theorems.hex_32.hex_fc.Thm_Formalism_BasicNotions_log_rdE_le_scL
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
theorem _root_.solution (D : D7) (L : SizeData₂ D) (S : SizesAt L) (P : ParameterChoice' D L) :
    |L.logOm| ≤ 6 + 2 * L.sc.L := by
  obtain ⟨_, _, _, _, _, _, hQD, _⟩ := S
  have hrd : 1 ≤ D.host.rdE := hQD.2.2.2.2.2.2.1
  have hdl : |L.logDerivativeAtOne| ≤ L.sc.L := hQD.2.2.2.2.2.1
  have hlrd : Real.log D.host.rdE ≤ L.sc.L := log_rdE_le_scL P
  have hlrd0 : 0 ≤ Real.log D.host.rdE := Real.log_nonneg hrd
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hlpi : Real.log Real.pi ≤ 3 := by
    have := Real.log_le_sub_one_of_pos hpi0
    linarith [Real.pi_le_four]
  have hlpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hg1 := Real.eulerMascheroniConstant_lt_two_thirds
  have hg0 := Real.one_half_lt_eulerMascheroniConstant
  have hv : Real.log (Real.pi / D.host.v) = Real.log Real.pi - Real.log D.host.rdE + Real.log 2 := by
    unfold Host.v
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by norm_num)]
    ring
  unfold SizeData₂.logOm
  rw [hv, abs_le]
  have hd := abs_le.1 hdl
  constructor <;> linarith [hd.1, hd.2]
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
