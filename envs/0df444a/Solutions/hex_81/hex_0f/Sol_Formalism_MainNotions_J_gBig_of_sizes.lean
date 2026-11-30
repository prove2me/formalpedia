-- Prove2me | solution 1 for Formalism.MainNotions.J.gBig_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:59:37.659159+00:00
-- url     : https://prove2.me/submissions/41f56448-ebff-4056-843b-4269f11de386

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu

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
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) : StandardLattice.GBig D := by
  have hfk : D.R.f ≤ D.R.k := D.R.f_le_k
  have hk : 5 ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    have := D.R.two_le_m
    omega

  have hb : 1 < L.sc.b := by
    have hL : 0 < L.sc.L := by
      unfold Formalism.BasicNotions.Scale.L
      exact Real.rpow_pos_of_pos (by linarith [L.sc.one_lt_alt]) _
    unfold Formalism.BasicNotions.Scale.b
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp L.sc.L := Real.exp_lt_exp.mpr hL
  unfold Formalism.MainNotions.SizesAt at hS
  have hG := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Formalism.MainNotions.SizeG at hG
  have h1 := (hG 0 0).1
  have hk0 : (0 : ℝ) ≤ D.R.k := by positivity
  have hkb : (D.R.k : ℝ) ≤ D.R.k * L.sc.b := by nlinarith
  have h8 : (D.R.k : ℝ) ^ 8 ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := by gcongr
  have hk8N : D.R.k ^ 8 ≤ D.host.g 0 := by
    have : ((D.R.k ^ 8 : ℕ) : ℝ) ≤ (D.host.g 0 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h6 : 5 ^ 6 ≤ D.R.k ^ 6 := Nat.pow_le_pow_left hk 6
  have hsplit : D.R.k ^ 8 = D.R.k ^ 2 * D.R.k ^ 6 := by ring
  have hff : 2 * D.R.f * D.R.k ≤ 2 * D.R.k * D.R.k := by
    have := Nat.mul_le_mul_right D.R.k hfk
    nlinarith
  have hkk : 2 * D.R.k * D.R.k + 2 < D.R.k ^ 8 := by
    rw [hsplit]
    nlinarith [Nat.mul_le_mul_left (D.R.k ^ 2) h6, Nat.mul_le_mul hk hk]
  refine ⟨0, ?_⟩
  apply Nat.lt_sub_of_add_lt
  linarith
end Formalism.MainNotions.J
