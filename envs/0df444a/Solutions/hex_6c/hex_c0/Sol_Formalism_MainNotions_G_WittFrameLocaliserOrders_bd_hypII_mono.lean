-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_hypII_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:39.232123+00:00
-- url     : https://prove2.me/submissions/8ed1ebb6-ba65-481b-b593-8ec9a9782f16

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
theorem _root_.solution {n' r : ℕ} [NeZero n'] {A B C A' B' C' : ℝ} (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C')
    (p : ℕ) (hp : 1 < p) (Fr : Frames n' r) (k L₁ N₁ G' : ℕ) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ) (c0 c'' cStar : ℕ)
    (Dd : ℝ) (h : HypII A' B' C' p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd) :
    HypII A B C p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd := by
  unfold HypII at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hla : 0 ≤ Real.log (a : ℝ) := Real.log_natCast_nonneg a
  have hlb : 0 ≤ Real.logb (p : ℝ) (a : ℝ) := by
    unfold Real.logb
    exact div_nonneg hla (Real.log_natCast_nonneg p)
  have hY : 0 ≤ Y := le_trans (Nat.cast_nonneg r) h4
  refine ⟨h1, h2, h3, h4, le_trans ?_ h5, h6, h7, le_trans ?_ h8, h9, le_trans ?_ h10⟩
  · gcongr
  · gcongr
  · gcongr
end Formalism.MainNotions.G.WittFrameLocaliserOrders
