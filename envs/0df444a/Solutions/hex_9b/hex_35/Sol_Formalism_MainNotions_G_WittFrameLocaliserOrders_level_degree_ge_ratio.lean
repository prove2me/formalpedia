-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.level_degree_ge_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:01:03.903333+00:00
-- url     : https://prove2.me/submissions/b822fd94-4ecc-45a2-ad91-21f58aeb0e59

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_22.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_oldest_mem_segment_letters
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution {n' r : ℕ} [NeZero n'] (CLa CD Csz : ℝ) (p : ℕ) (hp : 1 ≤ p) (Fr : Frames n' r)
    (k L₁ N₁ G' : ℕ) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ) (c0 c'' cStar : ℕ) (Dd : ℝ) (hV : Fr.Valid L₁ N₁)
    (hr : 1 ≤ r) (h : Formalism.MainNotions.SourceCleaning.HypII CLa CD Csz p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd) (j x : ℤ)
    (hx : x ∈ Fr.letters j) (hW : ¬ Fr.IsW j x) : (a : ℝ) / (p : ℝ) ^ G' ≤ Bo p Fr deg j x := by
  have hy := oldest_mem_segment_letters Fr L₁ N₁ hV hr j x hx hW
  unfold Formalism.MainNotions.SourceCleaning.HypII at h
  obtain ⟨g1, _, g3, _⟩ := h
  unfold Frames.letters at hy
  rw [Finset.mem_filter, Finset.mem_Icc] at hy
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
  have hdeg := (g3 _ hy3).1
  have hdist : Fr.dist j (Fr.oldest j x) ≤ G' := by
    unfold Frames.dist
    have h1 := g1 j
    unfold zF at h1
    exact Int.toNat_le.2 (by omega)
  unfold Bo levDeg
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : (p : ℝ) ^ (Fr.dist j (Fr.oldest j x)) ≤ (p : ℝ) ^ G' := pow_le_pow_right₀ hp' hdist
  have hpos : 0 < (p : ℝ) ^ (Fr.dist j (Fr.oldest j x)) := pow_pos (by linarith) _
  have hc : (0 : ℝ) ≤ c'' := Nat.cast_nonneg _
  exact div_le_div₀ (Nat.cast_nonneg _) (by linarith) hpos hpow
end Formalism.MainNotions.G.WittFrameLocaliserOrders
