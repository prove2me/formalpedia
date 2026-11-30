-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.ranks_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:30:09.112232+00:00
-- url     : https://prove2.me/submissions/06420685-40a0-4ca7-be55-bd0e577bab24

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_41.hex_28.Thm_Formalism_LFunctionChainParameters_UnitWeightPartition_deficit_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {W : H → Type} [∀ u0, Fintype (W u0)] {m : ℕ}
variable [∀ u0, Nonempty (W u0)]
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution : RanksOfPlaces (m := m) := by
  intro I F f bb hf hbb hd hP u
  obtain ⟨-, -, -, -, -, hu⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, hT4, -, -, hrank, -, -, -, -, -, -, hsmall⟩ := hu u
  have hf' : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hT : (4 : ℝ) ≤ (F.T u : ℝ) := by linarith
  have hdM : 0 < F.dM u := by
    have h0 : 0 ≤ F.dM u := Nat.cast_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · have := hd u
      rw [hrank, ← h, zero_mul] at this
      exact absurd this (lt_irrefl _)
  obtain ⟨-, d2, -, d4⟩ := UnitWeightPartition.deficit_bounds f (F.T u : ℝ) (F.dM u) (F.du u) hdM (by linarith) hrank
  have hlog : 0 ≤ (f : ℝ) * Real.log ((F.T u : ℝ) - 1) / ((F.T u : ℝ) - 2) :=
    div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by linarith)
  have hq : 0 ≤ 4 * (f : ℝ) / (F.T u : ℝ) := div_nonneg (by linarith) (by linarith)
  have h8 : 4 * (f : ℝ) / (F.T u : ℝ) * 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hbb hq
    linarith
  have h14 : 2 * (f : ℝ) / (F.T u : ℝ) ≤ 1 / 4 := by
    have e1 : 4 * (f : ℝ) / (F.T u : ℝ) * 2 = 4 * (2 * (f : ℝ) / (F.T u : ℝ)) := by ring
    linarith
  have h34 : 3 / 4 ≤ F.du u / F.dM u := by linarith
  have h1 : F.du u / F.dM u ≤ 1 := by linarith
  exact ⟨(le_div_iff₀ hdM).1 h34, by simpa using (div_le_iff₀ hdM).1 h1⟩
end Formalism.LFunctionChainParameters.LChain2
