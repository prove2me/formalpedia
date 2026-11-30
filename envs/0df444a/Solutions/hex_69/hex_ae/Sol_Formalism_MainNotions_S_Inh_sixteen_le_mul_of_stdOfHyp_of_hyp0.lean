-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.sixteen_le_mul_of_stdOfHyp_of_hyp0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:45:45.422298+00:00
-- url     : https://prove2.me/submissions/6ad5038d-dc0a-4125-8531-5fae99f0e59e

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
import Theorems.hex_81.hex_b1.Thm_Formalism_MainNotions_S_Inh_tau_index_set_nonempty
import Theorems.hex_61.hex_d2.Thm_Formalism_MainNotions_S_Inh_scale_base_pow_sixteen_le
import Theorems.hex_7a.hex_da.Thm_Formalism_MainNotions_sc_one_lt_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ : ℝ)
    (h : StdOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ) (hy : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) :
    16 ≤ Cβ * Ch := by
  have hb := Formalism.MainNotions.sc_one_lt_b large₂
  have hy' := hy
  obtain ⟨hS0, -, -⟩ := hy'
  have h16 := scale_base_pow_sixteen_le D large₂ C' Cl Cg cb Cu cT CT hS0
  obtain ⟨τ⟩ := tau_index_set_nonempty D
  obtain ⟨hs, -⟩ := h hy τ D.u₀ D.u₀
  obtain ⟨-, -, -, -, -, hka, -⟩ := hs
  rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ large₂.sc.b)] at hka
  exact (Real.rpow_le_rpow_left_iff hb).mp (le_trans h16 hka)
end Formalism.MainNotions.S.Inh
