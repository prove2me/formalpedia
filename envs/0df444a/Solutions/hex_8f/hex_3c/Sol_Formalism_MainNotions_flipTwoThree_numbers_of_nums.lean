-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.numbers_of_nums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:16:59.725411+00:00
-- url     : https://prove2.me/submissions/c1f176f1-6082-441f-8e47-7471389cbacd

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic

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
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {T g1 g2 : ℕ} {Cn x b L b' Sc eta : ℝ} (K : ℝ) (hK1 : 1 ≤ K) (hKx : K ≤ x)
    (h : Nums D T g1 g2 Cn x b L b' Sc eta) :
    Numbers (2 * Cn + 4) (x * b) b' L D.host.v (Real.log T) (Real.log ((g1 : ℝ) * g2)) eta (K * Sc)
      D.R.k D.R.m D.R.t (D.R.N D.R.m) := by
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic h
  obtain ⟨hb, hL, hT, hg1, hg2, hb', hSc, heta, hsm, hsq, hlin, hmn, hdl, hx, hv, hpow⟩ := h
  have hx0 : (0 : ℝ) < x := by linarith
  have hmt : (0 : ℝ) ≤ (D.R.m : ℝ) * D.R.t := by positivity
  have hm0 : (0 : ℝ) ≤ (D.R.m : ℝ) := by positivity
  refine ⟨hL1, hv, hL, by linarith, ?_, Real.log_natCast_nonneg _, ?_, ?_, ?_, ?_, ?_, rfl, by linarith,
    by positivity, ?_, hsq, hlin, hpow⟩
  · nlinarith
  · have : 0 ≤ (D.R.m : ℝ) * L := by positivity
    nlinarith
  · have : ((g1 : ℝ) * g2) = ((g1 * g2 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  · by_cases h1 : (g1 : ℝ) = 0
    · rw [h1, zero_mul, Real.log_zero]; positivity
    by_cases h2 : (g2 : ℝ) = 0
    · rw [h2, mul_zero, Real.log_zero]; positivity
    rw [Real.log_mul h1 h2]
    nlinarith
  · have := D.R.m_add_three_le_k; omega
  · have := D.R.two_le_m; omega
  · have h1 : x * (Sc + eta + (D.R.m : ℝ) * D.R.t) ≤ b' := by
      rw [le_div_iff₀ hx0] at hsm; linarith
    have h2 : K * (Sc + eta + (D.R.m : ℝ) * D.R.t) ≤ x * (Sc + eta + (D.R.m : ℝ) * D.R.t) :=
      mul_le_mul_of_nonneg_right hKx (by linarith)
    nlinarith
end Formalism.MainNotions.flipTwoThree
