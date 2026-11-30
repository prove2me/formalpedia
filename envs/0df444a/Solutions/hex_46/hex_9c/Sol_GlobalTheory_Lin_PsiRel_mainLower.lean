-- Prove2me | solution 1 for GlobalTheory.Lin.PsiRel.mainLower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:13.486765+00:00
-- url     : https://prove2.me/submissions/02fccdf1-5330-4c9c-9d0b-9ebb7a1748cc

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RepulsionStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalfStatement
import Definitions.hex_67.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExceptionalDirichletZeroUniqueZeroFreeRegionStatement
import Definitions.hex_3a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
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
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.PsiRel
namespace GlobalTheory.Lin.PsiRel
theorem _root_.solution (θ β V : ℝ) (hθ : θ ≤ 1) (h1 : 7 / 8 ≤ β) (h2 : β < 1) (hV : 8 ≤ V) :
    Real.exp V * min 1 ((1 - β) * V) / 4 ≤ Real.exp V - θ * ((Real.exp V) ^ β / β) := by
  set x := (1 - β) * V with hx
  have hx0 : 0 < x := by positivity
  have hb : 0 < β := by linarith
  have e1 : (Real.exp V) ^ β = Real.exp V * Real.exp (-x) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; rw [hx]; ring
  have e2 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have e3 : 8 * (1 - β) ≤ x := by rw [hx]; nlinarith
  have e4 : Real.exp (-x) / β ≤ 1 - min 1 x / 4 := by
    rw [div_le_iff₀ hb]; refine e2.trans ?_
    rw [div_le_iff₀ (by linarith)]
    rcases le_total 1 x with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]
      have : 0 ≤ (1 - x / 4) * (1 + x) := by apply mul_nonneg <;> linarith
      have h5 : (1 - x / 4) * (1 + x) * (1 - x / 8) ≤ (1 - x / 4) * (1 + x) * β := by
        gcongr; linarith
      nlinarith [mul_nonneg hx0.le (sub_nonneg.2 h), mul_nonneg hx0.le (mul_nonneg hx0.le hx0.le)]
  have hu := Real.exp_pos V
  have e5 : 0 < Real.exp (-x) / β := by positivity
  rw [e1, mul_div_assoc (Real.exp V) (Real.exp (-x))]
  have : θ * (Real.exp V * (Real.exp (-x) / β)) ≤ 1 * (Real.exp V * (1 - min 1 x / 4)) := by
    refine (mul_le_mul_of_nonneg_right hθ (by positivity)).trans ?_
    gcongr
  linarith
end GlobalTheory.Lin.PsiRel
