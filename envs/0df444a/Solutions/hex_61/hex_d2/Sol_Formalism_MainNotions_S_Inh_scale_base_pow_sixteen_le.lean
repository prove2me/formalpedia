-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.scale_base_pow_sixteen_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:07:17.795463+00:00
-- url     : https://prove2.me/submissions/da72cddf-8536-4d29-b228-de8e0cad9272

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT : ℝ)
    (h : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) : large₂.sc.b ^ (16 : ℝ) ≤ (kaS D)⁻¹ := by
  have hb := Formalism.MainNotions.sc_one_lt_b large₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hg1, -, hg2, -, -, -, -, hv, -⟩ := h
  have hk2 : (2 : ℝ) ≤ (D.R.k : ℝ) := by
    have h1 := D.R.m_add_three_le_k
    have h2 := D.R.two_le_m
    exact_mod_cast (show 2 ≤ D.R.k by omega)
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hb0 : 0 < large₂.sc.b := by linarith
  have hv0 : (0 : ℝ) < D.host.v := by linarith
  have hc : 2 * large₂.sc.b ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
  have h8 : (2 * large₂.sc.b) ^ 8 ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    first
    | exact pow_le_pow_left₀ (by linarith) hc 8
    | exact pow_le_pow_left (by linarith) hc 8
  have hgg := mul_le_mul hg1 hg2 (by positivity) (le_trans (by positivity) hg1)
  have e16 : large₂.sc.b ^ (16 : ℝ) = large₂.sc.b ^ (16 : ℕ) := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e16]
  unfold kaS gg
  rw [show D.host.ka = Real.pi / D.host.v from rfl, inv_div]
  have hpv : Real.pi / D.host.v ≤ 4 := le_trans (div_le_self hpi0.le hv) hpi
  have hpos : 0 < Real.pi / D.host.v := div_pos hpi0 hv0
  rw [le_div_iff₀ hpos]
  calc large₂.sc.b ^ 16 * (Real.pi / D.host.v) ≤ large₂.sc.b ^ 16 * 4 :=
        mul_le_mul_of_nonneg_left hpv (by positivity)
    _ ≤ 65536 * large₂.sc.b ^ 16 := by have := pow_pos hb0 16; linarith
    _ = (2 * large₂.sc.b) ^ 8 * (2 * large₂.sc.b) ^ 8 := by ring
    _ ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 * ((D.R.k : ℝ) * large₂.sc.b) ^ 8 :=
        mul_le_mul h8 h8 (by positivity) (by positivity)
    _ ≤ _ := hgg
end Formalism.MainNotions.S.Inh
