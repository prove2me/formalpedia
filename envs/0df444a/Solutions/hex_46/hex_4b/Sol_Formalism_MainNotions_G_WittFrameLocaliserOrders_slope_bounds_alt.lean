-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.slope_bounds_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:29.534851+00:00
-- url     : https://prove2.me/submissions/498636f9-f197-41a5-9c45-fadcc48d798a

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c1.hex_47.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_alphaMax_le_bound
import Theorems.hex_99.hex_cd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_hypothesis_numeric_bounds
import Theorems.hex_8d.hex_e0.Thm_Formalism_CountingSumsFrames_Top_paramsII0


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
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n' r : ℕ) [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k L₁ N₁ G' : ℕ) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ)
      (c0 c'' cStar : ℕ) (Dd : ℝ), 13 ≤ p → 2 ≤ r →
      Formalism.MainNotions.SourceCleaning.HypII C (C + 1) C p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd → TwistBound p Fr (p ^ G') →
      1 ≤ (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a →
      r ≤ N₁ → 1 ≤ L₁ → L₁ ≤ G' → 1 ≤ Fr.J → Fr.J * r ≤ Fr.TT.card →
      ∀ j x : ℤ, (a : ℝ) / (p : ℝ) ^ G' ≤ Bo p Fr deg j x →
        (mStar p Fr k N₁ (p ^ G') (cPrime n' r Fr.TT.card c0 c'' cStar) : ℝ) ≤ (sl p Fr deg Y k j x : ℝ) ∧
          (sl p Fr deg Y k j x : ℝ) ≤ Bo p Fr deg j x / 100 := by
  obtain ⟨C, hC, H⟩ := Formalism.CountingSumsFrames.Top.paramsII0 1 1 le_rfl le_rfl
  refine ⟨C, hC, ?_⟩
  intro n' r _ p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd hp hr hII hT hX h1 h2 h3 h6 h7 j x hB
  have hcore := hypothesis_numeric_bounds C hC p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd 0 hp hr hII hX h1 h2 h3
    (Nat.zero_le _) (Nat.zero_le _) h6 h7
  have hal : ((alphaMax p Fr k : ℕ) : ℝ) ≤ 1 + r * k * Formalism.CountingSumsFrames.QII p G' := by
    have := alphaMax_le_bound p Fr k (p ^ G') hT
    unfold Formalism.CountingSumsFrames.QII
    exact_mod_cast this
  obtain ⟨_, hs, _⟩ := H p r Fr.TT.card N₁ 0 Fr.J k n' L₁ G' Y a (alphaMax p Fr k : ℝ) c0 c'' ⌊Dd⌋₊ cStar hcore
    (Nat.cast_nonneg _) hal
  obtain ⟨hs1, hs2⟩ := hs (Bo p Fr deg j x) hB
  have hms : ((mStar p Fr k N₁ (p ^ G') (cPrime n' r Fr.TT.card c0 c'' cStar) : ℕ) : ℝ) =
      Formalism.CountingSumsFrames.mStarII N₁ k (Formalism.CountingSumsFrames.QII p G') (Formalism.CountingSumsFrames.cPrII r Fr.TT.card n' c0 c'' cStar)
        (alphaMax p Fr k : ℝ) := by
    unfold mStar cPrime Formalism.CountingSumsFrames.mStarII Formalism.CountingSumsFrames.cPrII Formalism.CountingSumsFrames.omII Formalism.CountingSumsFrames.QII
    push_cast
    ring
  have hsl : Formalism.CountingSumsFrames.slII Y k (Bo p Fr deg j x) = (sl p Fr deg Y k j x : ℝ) := rfl
  have hpos : 0 ≤ 100 * (r : ℝ) ^ 2 * Formalism.CountingSumsFrames.cPrII r Fr.TT.card n' c0 c'' cStar + 24 * ((N₁ : ℝ) + r) * c0 := by
    unfold Formalism.CountingSumsFrames.cPrII Formalism.CountingSumsFrames.omII
    positivity
  rw [hsl] at hs1 hs2
  refine ⟨?_, hs2⟩
  rw [hms]
  linarith
end Formalism.MainNotions.G.WittFrameLocaliserOrders
