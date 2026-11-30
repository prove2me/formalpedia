-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_scaledT_forces_CT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:49.227125+00:00
-- url     : https://prove2.me/submissions/84392d0c-87dd-4294-b02a-4323e035fc31

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT : ℝ)
    (h : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) (hb : 1 < large₂.sc.b) (w : D.what₂.Word)
    (hT : 1 ≤ Tr D w * Bridge.kaS D ^ (2 * D.R.rS)) : ((32 * D.R.rS : ℕ) : ℝ) ≤ CT * (D.R.m : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hg1, -, hg2, -, -, -, -, hv, -, -, -, hTr, -, -⟩ := h
  have hk5 : (5 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    have := D.R.two_le_m
    exact_mod_cast (show 5 ≤ D.R.k by omega)
  have hb0 : 0 < large₂.sc.b := by linarith
  have h8 : 0 ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by positivity
  have hgg : ((D.R.k : ℝ) * large₂.sc.b) ^ 16 ≤ gg D := by
    unfold gg
    calc ((D.R.k : ℝ) * large₂.sc.b) ^ 16 = ((D.R.k : ℝ) * large₂.sc.b) ^ 8 * ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by ring
      _ ≤ (D.host.g 0 : ℝ) * D.host.g 1 := mul_le_mul hg1 hg2 h8 (le_trans h8 hg1)
  have hgpos : 0 < gg D := lt_of_lt_of_le (by positivity) hgg
  have hka : D.host.ka ≤ 4 := by
    unfold Host.ka
    rw [div_le_iff₀ (by linarith)]
    linarith [Real.pi_le_four]
  have hka_pos : 0 < D.host.ka := by
    unfold Host.ka
    exact div_pos Real.pi_pos (by linarith)
  have hkaS_pos : 0 < Bridge.kaS D := by
    unfold Bridge.kaS
    exact div_pos hka_pos hgpos
  have hkaS : Bridge.kaS D * large₂.sc.b ^ 16 ≤ 1 := by
    have hk16 : (5 : ℝ) ^ 16 ≤ (D.R.k : ℝ) ^ 16 := by gcongr
    have hb16 : 0 < large₂.sc.b ^ 16 := by positivity
    have e : ((D.R.k : ℝ) * large₂.sc.b) ^ 16 = (D.R.k : ℝ) ^ 16 * large₂.sc.b ^ 16 := mul_pow _ _ _
    unfold Bridge.kaS
    rw [div_mul_eq_mul_div, div_le_one hgpos]
    nlinarith [hka, hgg, e, hk16, hb16]
  have hpow : (Bridge.kaS D * large₂.sc.b ^ 16) ^ (2 * D.R.rS) ≤ 1 :=
    pow_le_one₀ (mul_pos hkaS_pos (pow_pos hb0 16)).le hkaS
  have hB : 0 < (large₂.sc.b ^ 16) ^ (2 * D.R.rS) := by positivity
  have hTr0 : 0 ≤ Tr D w := le_trans (Real.rpow_nonneg hb0.le _) (hTr w).1
  have hTw := (hTr w).2
  rw [mul_pow] at hpow
  have hle : (large₂.sc.b ^ 16) ^ (2 * D.R.rS) ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ)) := by
    nlinarith [hTw, hT, hpow, hB, hTr0]
  rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff hb] at hle
  push_cast at hle ⊢
  linarith
end Formalism.MainNotions.S.Inh
