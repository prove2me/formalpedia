-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.hypothesis_numeric_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:26.580851+00:00
-- url     : https://prove2.me/submissions/91aaa78d-a8a6-4ced-aa7d-c730f6d6c1df

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' r : ℕ} [NeZero n'] (C : ℝ) (hC : 1 ≤ C) (p : ℕ) (Fr : Frames n' r) (k L₁ N₁ G' : ℕ)
    (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ) (c0 c'' cStar : ℕ) (Dd : ℝ) (Ns : ℕ) (hp : 13 ≤ p) (hr : 2 ≤ r)
    (h : Formalism.MainNotions.SourceCleaning.HypII C (C + 1) C p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd)
    (hX : 1 ≤ (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a)
    (h1 : r ≤ N₁) (h2 : 1 ≤ L₁) (h3 : L₁ ≤ G') (h4 : Ns ≤ N₁) (h5 : Ns ≤ 2 * Fr.TT.card) (h6 : 1 ≤ Fr.J)
    (h7 : Fr.J * r ≤ Fr.TT.card) :
    Formalism.CountingSumsFrames.HypII C p r Fr.TT.card N₁ Ns Fr.J k n' L₁ G' Y a c0 c'' ⌊Dd⌋₊ cStar := by
  unfold Formalism.MainNotions.SourceCleaning.HypII at h
  obtain ⟨_, g2, _, g4, g5, g6, g7, g8, g9, g10⟩ := h
  have e : (C + 1) * (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a =
      C * (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a + (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a := by ring
  have e2 : C * (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a =
      C * ((Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a) := by ring
  have hCX : 0 ≤ C * (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a := by
    rw [e2]; exact mul_nonneg (by linarith) (by linarith)
  have hD0 : 0 ≤ Dd := by linarith
  have hfl := Nat.floor_le hD0
  have hfl2 := Nat.lt_floor_add_one Dd
  refine ⟨hp, hr, h1, ?_, g4, g5, by omega, ?_, by linarith, ?_, g10, h2, h3, h4, h5, h6, h7⟩
  · exact_mod_cast g2
  · have e3 : ((L₁ : ℤ) - 1) = ((L₁ - 1 : ℕ) : ℤ) := by omega
    rw [e3, zpow_natCast] at g7
    exact g7
  · have : ((8 * (⌊Dd⌋₊ + 1) : ℕ) : ℝ) ≤ (cStar : ℝ) := by push_cast; linarith
    exact_mod_cast this
end Formalism.MainNotions.G.WittFrameLocaliserOrders
