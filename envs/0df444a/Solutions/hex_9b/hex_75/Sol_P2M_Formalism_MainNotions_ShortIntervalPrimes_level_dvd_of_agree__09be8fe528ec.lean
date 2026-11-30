-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ShortIntervalPrimes_level_dvd_of_agree__09be8fe528ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:28.654901+00:00
-- url     : https://prove2.me/submissions/05c7d1ef-b2f5-4d21-9a0a-020316fb7696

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
import Theorems.hex_ba.hex_bc.Thm_Formalism_MainNotions_ShortIntervalPrimes_changeLevel_natCast
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {N M M' : ℕ} [NeZero N] (hM : M ≠ 0) (hM' : M' ≠ 0) (χ : DirichletCharacter ℂ N)
    (hp : χ.IsPrimitive) (ψ : DirichletCharacter ℂ M')
    (h : ∀ a : ℕ, a.Coprime M → χ (a : ZMod N) = ψ (a : ZMod M')) : N ∣ M' := by
  have hL : N * M * M' ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne N) hM) hM'
  have : NeZero (N * M * M') := ⟨hL⟩
  have d1 : N ∣ N * M * M' := ⟨M * M', by ring⟩
  have d2 : M' ∣ N * M * M' := ⟨N * M, by ring⟩
  have d3 : M ∣ N * M * M' := ⟨N * M', by ring⟩
  have key : changeLevel d1 χ = changeLevel d2 ψ := by
    ext u
    have hc : ((u : ZMod (N * M * M')).val).Coprime (N * M * M') := ZMod.val_coe_unit_coprime u
    have hu : (((u : ZMod (N * M * M')).val : ℕ) : ZMod (N * M * M')) = u := ZMod.natCast_zmod_val _
    rw [← hu, changeLevel_natCast d1 χ _ hc, changeLevel_natCast d2 ψ _ hc]
    exact h _ (Nat.Coprime.coprime_dvd_right d3 hc)
  have c1 : conductor (changeLevel d1 χ) = N := by rw [conductor_changeLevel]; exact hp
  have c2 : conductor (changeLevel d2 ψ) = conductor ψ := by rw [conductor_changeLevel]
  rw [← c1, key, c2]
  exact conductor_dvd_level ψ
end Formalism.MainNotions.ShortIntervalPrimes
