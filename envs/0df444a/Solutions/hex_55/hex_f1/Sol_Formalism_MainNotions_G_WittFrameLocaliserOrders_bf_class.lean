-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:14:35.947057+00:00
-- url     : https://prove2.me/submissions/999da77f-c8c5-4dc8-8848-e65bc40fa77f

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec
import Theorems.hex_8a.hex_6c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cu
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {b : ℤ} (h : bf_MT TT r u b) (hu : 1 ≤ u) {y : ℤ} (hy : posOf n' y ∈ TT) (h1 : b ≤ y)
    (h2 : y < b + ((6 * r + 1 : ℕ) : ℤ) * u) :
    ∃ c, Even c ∧ 1 ≤ c ∧ c ≤ 6 * r + 1 ∧ y = bf_tp TT u b c := by
  have hU : (0 : ℤ) < u := by exact_mod_cast hu
  have hd0 : 0 ≤ (y - b) / (u : ℤ) := Int.ediv_nonneg (by linarith) hU.le
  have hd1 : (y - b) / (u : ℤ) * u ≤ y - b := Int.ediv_mul_le _ hU.ne'
  have hd2 : y - b < ((y - b) / (u : ℤ) + 1) * u := Int.lt_ediv_add_one_mul_self _ hU
  obtain ⟨c0, hc0⟩ := Int.eq_ofNat_of_zero_le hd0
  rw [hc0] at hd1 hd2
  have hcast : ((c0 + 1 : ℕ) : ℤ) * u = (c0 : ℤ) * u + u := by push_cast; ring
  have hle : c0 + 1 ≤ 6 * r + 1 := by
    by_contra hcon
    have := bf_cu (show 6 * r + 1 ≤ c0 by omega) u
    linarith
  have lo : b + ((c0 + 1 : ℕ) : ℤ) * u - u ≤ y := by rw [hcast]; linarith
  have hi : y < b + ((c0 + 1 : ℕ) : ℤ) * u := by rw [hcast]; linarith
  rcases Nat.even_or_odd (c0 + 1) with he | ho
  · exact ⟨c0 + 1, he, by omega, hle, (bf_tp_spec TT r u h (by omega) hle he).2 y lo hi hy⟩
  · exact absurd hy ((h (c0 + 1) (by omega) hle).1 ho y lo hi)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
