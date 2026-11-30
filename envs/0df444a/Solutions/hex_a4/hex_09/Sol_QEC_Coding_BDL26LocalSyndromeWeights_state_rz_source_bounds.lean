-- Prove2me | solution 1 for QEC.Coding.BDL26LocalSyndromeWeights.state_rz_source_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T02:57:08.505078+00:00
-- url     : https://prove2.me/submissions/29052f27-6bdf-48ff-b35f-24da636be8c8

import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_25.hex_0a.Def_QEC_Coding_FiniteAlternatingConstruction_LocalSyndromeWeights
import Theorems.hex_4a.hex_2f.Thm_QEC_Coding_BDL26LocalSyndromeWeights_state_rzWeightFactor_bounds

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LocalSyndromeWeights
open Classical BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26ReplacementSupport BDL26GraphQuantitativeBounds
open BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26FiniteAlternatingCore BDL26DecodingGraph BDL26BoundedValence
open scoped BigOperators Classical
namespace QEC.Coding.BDL26LocalSyndromeWeights
theorem _root_.solution (S : OddScale) (n : ℕ) (z : (state S n).presentation.Z)
    (A : Finset (Word Bit (RZFiber (state S n).presentation S z)))
    (beta : ℝ) (hA : ∀ x ∈ A, x ≠ 0) :
    0 ≤ rzWeightFactor (state S n).presentation S z A (beta/4) ∧
      rzWeightFactor (state S n).presentation S z A (beta/4) ≤ sourceEnvelope S beta :=
  state_rzWeightFactor_bounds S n z A (beta/4) hA
end QEC.Coding.BDL26LocalSyndromeWeights
