-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.threshold_ge_odd_position
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:18:39.11118+00:00
-- url     : https://prove2.me/submissions/12dcd871-7169-4a39-ace1-fd9a67f51982

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {J : ℕ} (nL : ZMod J → ℕ) (K : ℕ) [NeZero K] (ka : ZMod J → ℕ → Fin K → ℤ) (j : ZMod J) (u : ℕ)
theorem solution (h : ¬ Even (posU Fr (nL j) (segZ j) u)) :
    (ka j u 0 : ℝ) + mS + slU Fr p deg Y k nL j (u + 1) ≤ thStar Fr p deg Y k mS nL K ka j (u + 1) := by
  unfold thStar slU
  have h' : 1 ≤ u + 1 ∧ ¬ Even (posU Fr (nL j) (segZ j) (u + 1 - 1)) := ⟨by omega, by simpa using h⟩
  simp only [if_pos h']
  exact le_max_of_le_right (le_max_of_le_right (by simp))
