-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.thin_of_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:49:22.683559+00:00
-- url     : https://prove2.me/submissions/b4d0e461-590f-4f1d-8427-d5cd047192fa

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_e3.hex_24.Thm_Formalism_MainNotions_ShortIntervalPrimes_thin_of_zeroFree
import Theorems.hex_7b.hex_06.Thm_Formalism_MainNotions_ShortIntervalPrimes_invE_holds
import Theorems.hex_31.hex_b7.Thm_Formalism_MainNotions_ShortIntervalPrimes_zeroFreeE_of
import Theorems.hex_d1.hex_ce.Thm_Formalism_MainNotions_ShortIntervalPrimes_small_no_zero_le
import Theorems.hex_97.hex_22.Thm_Formalism_MainNotions_ShortIntervalPrimes_realNoExcE_of
import Theorems.hex_c3.hex_0d.Thm_Formalism_MainNotions_ShortIntervalPrimes_lambda_size_bound_mono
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (eps c6 C7 C11 : ℝ) (B : ℕ) (heps : 0 < eps) (hc6 : 0 < c6) (hC7 : 0 < C7) (hC11 : 0 < C11) :
    ∃ c' x0 : ℝ, 0 < c' ∧ 1 < x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ (D : D7) (Cq : ℝ), oddQS D ≤ B → RealBoxE D →
      Real.log (NE D : ℝ) ≤ 8 * x ^ (eps / 5) * Real.log x ^ 2 → adm6 D Cq c6 → adm7 D C7 → adm11 D C11 →
      CondE D → RealClassE D → ThinE D x eps c' := by
  obtain ⟨c0, hc0, hq⟩ := small_no_zero_le (8 * B)
  have hcm : 0 < min c6 c0 := lt_min hc6 hc0
  obtain ⟨c', x0, hc', hx0, h⟩ := thin_of_zeroFree eps C7 C11 (min (min c6 c0) (1 / 400)) heps hC7 hC11
    (lt_min hcm (by norm_num))
  refine ⟨c', x0, hc', hx0, fun x hx D Cq hodd hB hlog h6 h7 h11 hcond hcl => ?_⟩
  have hq' : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → 3 ≤ N → N ≤ 8 * oddQS D → ∀ b : ℝ,
      1 - min c6 c0 ≤ b → b ≤ 1 → DirichletCharacter.LFunction χ b ≠ 0 :=
    fun N _ χ hp h3 h8 b hb hb1 => hq N χ hp h3 (by omega) b (by linarith [min_le_right c6 c0]) hb1
  exact h x hx D hlog h7 h11 (zeroFreeE_of hcm D (lambda_size_bound_mono (min_le_left _ _) h6) hcond
    (realNoExcE_of D (min c6 c0) hcm.le hB hq' hcl hcond)) hcond (invE_holds D)
end Formalism.MainNotions.ShortIntervalPrimes
