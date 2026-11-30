-- Prove2me | solution 1 for Formalism.ZF.mertensInequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T11:55:31.540519+00:00
-- url     : https://prove2.me/submissions/be4b6202-42a9-48f6-a8a4-4f29f0dd460e

import Definitions.hex_56.hex_ef.Def_Formalism_ZeroFreeRegion_SmallHeightLogDeriv
import Definitions.hex_25.hex_f8.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ThreeFourOne
import Theorems.hex_8c.hex_fb.Thm_Formalism_ZF_VonMangoldtMertensInequality_re_term_vonMangoldt
import Theorems.hex_32.hex_6b.Thm_Formalism_ZF_VonMangoldtMertensInequality_hasSum_re_L
import Theorems.hex_46.hex_23.Thm_Formalism_ZF_VonMangoldtMertensInequality_comb_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction
noncomputable section
open Formalism Formalism.ZF
open VonMangoldtMertensInequality
namespace Formalism.ZF
theorem _root_.solution : ThreeFourOne := by
  intro σ t hσ
  have h0 := hasSum_re_L hσ 0
  have h1 := hasSum_re_L hσ t
  have h2 := hasSum_re_L hσ (2 * t)
  have hs := ((h0.mul_left 3).add (h1.mul_left 4)).add h2
  have key := HasSum.nonneg (fun n => ?_) hs
  · have e0 : ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) = σ := by simp
    have e2 : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) = σ + 2 * t * I := by push_cast; ring
    rw [e0, e2] at key
    exact key
  · by_cases hn : n = 0
    · subst hn
      simp [LSeries.term_zero]
    · rw [re_term_vonMangoldt hn, re_term_vonMangoldt hn, re_term_vonMangoldt hn]
      have ha : 0 ≤ Λ n * Real.exp (-σ * Real.log n) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
      have hc := comb_nonneg _ (t * Real.log n) ha
      rw [zero_mul, Real.cos_zero, mul_one, show 2 * t * Real.log n = 2 * (t * Real.log n) by ring]
      linarith
end Formalism.ZF
