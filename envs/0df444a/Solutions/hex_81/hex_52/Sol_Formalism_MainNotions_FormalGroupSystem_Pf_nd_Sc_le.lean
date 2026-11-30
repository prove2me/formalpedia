-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nd_Sc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:54.12498+00:00
-- url     : https://prove2.me/submissions/c17dedc2-2a8c-41e0-aba4-2dd3093fa7b7

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_x_ge
import Theorems.hex_f2.hex_1e.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__nonneg_6e3082cd7a74
import Theorems.hex_5e.hex_f4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_n_ge
import Theorems.hex_d1.hex_8d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_m_ge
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hS : Formalism.MainNotions.SizesAt L) : 4 * L.Sc ≤ L.sc.a := by
  have hS' := hS
  unfold Formalism.MainNotions.SizesAt at hS'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hE, -⟩ := hS'
  unfold Formalism.MainNotions.SizeEta at hE
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hE
  have hx : (1 : ℝ) ≤ L.sc.x := nd_x_ge
  have hx0 : (0 : ℝ) < L.sc.x := by linarith
  have hn : (1 : ℝ) ≤ (D.R.n : ℝ) := nd_n_ge
  have hm : (2 : ℝ) ≤ (D.R.m : ℝ) := nd_m_ge
  have hb' : 0 ≤ L.sc.b' := nd_b'_nonneg
  have hw0 : 0 ≤ L.sc.w'' D.R.n := by
    unfold Scale.w''
    exact div_nonneg hb' (mul_nonneg hx0.le (by positivity))
  have heta : 0 ≤ L.etaSz := le_trans (by positivity) h1
  have hSc : 0 < L.Sc := L.Sc_pos
  have hL : L.sc.L ≤ L.sc.x := by
    unfold Scale.L
    calc L.sc.x ^ L.sc.eps ≤ L.sc.x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith [L.sc.eps_lt])
      _ = L.sc.x := Real.rpow_one _
  have hwx : L.sc.w'' D.R.n * L.sc.x ≤ L.sc.b' := by
    unfold Scale.w''
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hx0 (by linarith))]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx0.le hn) hb'
  have hX : 2 ≤ L.sc.X' := by
    unfold Scale.X'
    have h1' : (1 : ℝ) ≤ L.sc.x ^ (L.sc.eps / 3) := Real.one_le_rpow hx (by linarith [L.sc.eps_pos])
    linarith [Real.add_one_le_exp (L.sc.x ^ (L.sc.eps / 3))]
  have ha : 0 ≤ L.sc.a := by
    unfold Scale.a Scale.b
    exact mul_nonneg hx0.le (Real.exp_pos _).le
  have hb'a : 2 * L.sc.b' ≤ L.sc.a := by
    unfold Scale.b'
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hX ha]
  linarith [mul_le_mul_of_nonneg_left hL hw0, mul_le_mul_of_nonneg_right hm (add_nonneg hSc.le heta)]
end Formalism.MainNotions.FormalGroupSystem.Pf
