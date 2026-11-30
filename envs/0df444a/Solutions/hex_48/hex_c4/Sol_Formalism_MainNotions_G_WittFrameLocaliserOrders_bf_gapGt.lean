-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_gapGt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:55.096826+00:00
-- url     : https://prove2.me/submissions/0754a36c-a160-4f44-9118-9b278b69ea70

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_10.hex_5c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {L₂ : ℕ} (hL : L₂ < u) (j : ℤ) {b : ℤ} (h : bf_MT TT r u b) {c : ℕ} (h1 : 1 ≤ c)
    (h2 : c ≤ 6 * r + 1) (he : Even c) : (bf_F TT r u J B).GapGt L₂ j (bf_tp TT u b c) := by
  intro y hy hlt _
  have hy' : posOf n' y ∈ TT := (mem_filter.1 hy).2
  have := bf_gap TT r u h h1 h2 he hy' hlt
  have hL' : (L₂ : ℤ) < u := by exact_mod_cast hL
  linarith
end Formalism.MainNotions.G.WittFrameLocaliserOrders
