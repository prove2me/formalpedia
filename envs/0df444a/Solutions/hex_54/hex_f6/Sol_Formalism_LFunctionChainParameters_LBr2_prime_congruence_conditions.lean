-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.prime_congruence_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:16:13.6067+00:00
-- url     : https://prove2.me/submissions/773561a4-3139-441b-ba95-ed224e012203

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology ArithmeticFunction DirichletCharacter
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBr2
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
namespace Formalism.LFunctionChainParameters.LBr2
theorem _root_.solution : PrimeCongruenceHypotheses := by
  intro q d hq hd h8 h16 hs
  obtain ⟨r, s, hrs, hr, hs⟩ := hs
  refine ⟨hq, hd, h8, h16, ?_⟩
  have := Fact.mk hq
  have h4 : 4 * ((d + 1) / 4) = d + 1 := by omega
  have h4' : (4 : ZMod q) * (((d + 1) / 4 : ℕ) : ZMod q) = (d : ZMod q) + 1 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod q) h4
  have two : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hq.two_le
    omega
  have sqr : ∀ t : ZMod q, t ^ 2 - t + (((d + 1) / 4 : ℕ) : ZMod q) = 0 → (2 * t - 1) ^ 2 = -(d : ZMod q) := by
    intro t ht
    linear_combination 4 * ht - h4'
  have hne : ((-(d : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have h0' : -(d : ZMod q) = 0 := by exact_mod_cast h0
    have e1 : 2 * r - 1 = 0 := by
      have := sqr r hr
      rw [h0'] at this
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have e2 : 2 * s - 1 = 0 := by
      have := sqr s hs
      rw [h0'] at this
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    apply hrs
    have : (2 : ZMod q) * (r - s) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h two
    · exact sub_eq_zero.1 h
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff q hne]
  refine ⟨2 * r - 1, ?_⟩
  have := sqr r hr
  push_cast
  rw [← this]
  ring
end Formalism.LFunctionChainParameters.LBr2
