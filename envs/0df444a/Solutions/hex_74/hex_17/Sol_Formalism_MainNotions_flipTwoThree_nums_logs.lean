-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.nums_logs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:36:57.626905+00:00
-- url     : https://prove2.me/submissions/99945bff-045f-4bce-8c14-1ff4581eb1f0

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {T g1 g2 : ℕ} {Cn x b L b' Sc eta : ℝ}
    (hN : Nums D T g1 g2 Cn x b L b' Sc eta) :
    (∀ n : ℕ, 1 ≤ n → n ≤ D.R.N D.R.m → Real.log n ≤ L) ∧ Real.log D.host.v ≤ L ∧ Real.log (x * b) ≤ L ∧
      8 ≤ x * b ∧ Sc ≤ b' ∧ eta + 1 ≤ b' := by
  obtain ⟨hL1, hCn, hb'4, hbb', hNb, hSe, hL, h8⟩ := b_nums hN
  obtain ⟨hb, -, -, -, -, -, hSc, heta, -, -, -, -, -, hx, hv, -⟩ := hN
  have hmt : (0 : ℝ) ≤ D.R.m * D.R.t := by positivity
  have hxb : 8 ≤ x * b := by nlinarith [mul_le_mul hx (hb'4.trans hbb') (by norm_num) (by linarith)]
  have hxbv : x * b ≤ x * b * D.host.v := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x * b) (by linarith : (0 : ℝ) ≤ D.host.v - 1)]
  have hbxb : b ≤ x * b := by nlinarith
  refine ⟨fun n hn1 hnN => ?_, ?_, ?_, hxb, by linarith, by linarith⟩
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnN' : (n : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast hnN
    have hle : (n : ℝ) ≤ x * b * D.host.v := by linarith
    exact (Real.log_le_log hn hle).trans hL
  · have hle : D.host.v ≤ x * b * D.host.v := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x * b - 1) (by linarith : (0 : ℝ) ≤ D.host.v)]
    exact (Real.log_le_log (by linarith) hle).trans hL
  · exact (Real.log_le_log (by linarith) hxbv).trans hL
end Formalism.MainNotions.flipTwoThree
