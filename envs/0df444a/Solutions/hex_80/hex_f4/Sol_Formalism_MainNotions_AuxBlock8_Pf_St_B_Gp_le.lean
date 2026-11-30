-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.B.Gp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:19.18956+00:00
-- url     : https://prove2.me/submissions/078eaf5d-03af-4b46-8f66-917301ead592

import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB
import Theorems.hex_c4.hex_02.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_B_inv_delta1
import Theorems.hex_47.hex_de.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_B_one_le_xpow
import Theorems.hex_30.hex_ef.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_rG_rE
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St Formalism.MainNotions.AuxBlock8.Pf.St.B
namespace Formalism.MainNotions.AuxBlock8.Pf.St.B
theorem _root_.solution (s : Scale) (hx : Real.exp 1 ≤ s.x) :
    (Gp s : ℝ) ≤ cGE s.eps * Real.log s.x * s.x ^ (s.eps / 8) := by
  have he := s.eps_pos
  have hx0 := sc_x_pos s
  have lx1 : 1 ≤ Real.log s.x := (Real.le_log_iff_exp_le hx0).2 hx
  have hy1 : 1 ≤ s.x ^ (s.eps / 8) := one_le_xpow s _ (by positivity)
  have hU : ((goodU s.delta1 : ℕ) : ℝ) ≤ 2 * s.x ^ (s.eps / 8) := by
    unfold goodU
    rw [inv_delta1]
    have := Nat.ceil_lt_add_one (le_trans zero_le_one hy1)
    linarith
  have hM : ((orbitSmallMultiplicity (rG s) (hG s) s.x : ℕ) : ℝ) ≤ ((2 + 8 * s.eps + 3) * 10 ^ (6 * rE s.eps + 1) + 1) * Real.log s.x := by
    unfold orbitSmallMultiplicity hG
    rw [rG_rE, zpow_neg, div_inv_eq_mul, zpow_natCast]
    have h0 : 0 ≤ (2 + 8 * s.eps + 3) * Real.log s.x * 10 ^ (6 * rE s.eps + 1) := by positivity
    have := Nat.ceil_lt_add_one h0
    nlinarith
  unfold Gp goodG' goodEll
  push_cast
  rw [rG_rE] at hM ⊢
  unfold cGE
  have h5 : ((orbitSmallMultiplicity (rE s.eps) (hG s) s.x : ℕ) : ℝ) + 5 ≤
      (((2 + 8 * s.eps + 3) * 10 ^ (6 * rE s.eps + 1) + 1) + 5) * Real.log s.x := by nlinarith
  have h6 : (6 * (rE s.eps : ℝ) + 1) * ((goodU s.delta1 : ℕ) : ℝ) ≤ (6 * (rE s.eps : ℝ) + 1) * (2 * s.x ^ (s.eps / 8)) :=
    mul_le_mul_of_nonneg_left hU (by positivity)
  calc (((orbitSmallMultiplicity (rE s.eps) (hG s) s.x : ℕ) : ℝ) + 5) * ((6 * (rE s.eps : ℝ) + 1) * ((goodU s.delta1 : ℕ) : ℝ))
      ≤ ((((2 + 8 * s.eps + 3) * 10 ^ (6 * rE s.eps + 1) + 1) + 5) * Real.log s.x) *
          ((6 * (rE s.eps : ℝ) + 1) * (2 * s.x ^ (s.eps / 8))) :=
        mul_le_mul h5 h6 (by positivity) (by positivity)
    _ = _ := by ring
end Formalism.MainNotions.AuxBlock8.Pf.St.B
