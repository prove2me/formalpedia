-- Prove2me | solution 1 for Formalism.MainNotions.J.tau_sum_bound_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:01:43.033081+00:00
-- url     : https://prove2.me/submissions/f220b02a-addd-4b3d-8585-29a32fd875e6

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Theorems.hex_8a.hex_6f.Thm_Formalism_MainNotions_J_sc_a_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {C C' bo : ℝ} (hC : C ≤ C') (h : Formalism.MainNotions.CornerGLContinuity.WeightSumBound D L C bo) : Formalism.MainNotions.CornerGLContinuity.WeightSumBound D L C' bo := by
  have ha : 0 < L.sc.a := lt_trans one_pos (sc_a_pos L.sc)
  have hX : 0 ≤ Real.log L.sc.X' := by
    unfold Scale.X'
    rw [Real.log_exp]
    exact Real.rpow_nonneg (lt_trans one_pos L.sc.one_lt_alt).le _
  have hn : 0 ≤ (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a * Real.log L.sc.X' := by positivity
  have e : ∀ c : ℝ, c * D.R.m * (D.host.TT.card : ℝ) * L.sc.a * Real.log L.sc.X' =
      c * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a * Real.log L.sc.X') := fun c => by ring
  unfold Formalism.MainNotions.CornerGLContinuity.WeightSumBound at h ⊢
  rw [e C']
  rw [e C] at h
  linarith [mul_le_mul_of_nonneg_right hC hn]
end Formalism.MainNotions.J
