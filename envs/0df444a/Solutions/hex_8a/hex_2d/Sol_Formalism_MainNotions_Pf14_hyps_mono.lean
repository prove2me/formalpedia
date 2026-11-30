-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.hyps_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:46.159619+00:00
-- url     : https://prove2.me/submissions/247bab1e-09f7-40b0-840b-3081c05f8182

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {C C' : ℝ} (hC : 1 ≤ C) (hCC : C ≤ C') {p n' m r : ℕ} {TT : Finset (Fin n')} {L₁ L₂ : ℕ}
    {de h x : ℝ} {lam0 : Fin n' → Fin (m + 1) → ℤ} {aT bT : Fin n' → ℤ} {a Y : ℝ} {cpp c0 Dp cStar : ℕ}
    (H : Hyps C' p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar) :
    Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar := by
  have hB := hyps_basic (le_trans hC hCC) H
  obtain ⟨hp, hr, hOrb, hNsq, hW, hrY, hLa, hNm, hL1, hDp, hcS, ha⟩ := H
  have ha2 : (2 : ℝ) ≤ a := hB.two_le_a
  have hY0 : (0 : ℝ) ≤ Y := le_trans (by norm_num) hB.two_le_Y
  have hlog : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hlogb : 0 ≤ Real.logb p a := Real.logb_nonneg (by exact_mod_cast (by omega : 1 < p)) (by linarith)
  have hd : 0 ≤ C' - C := by linarith
  unfold Hyps
  refine ⟨hp, hr, hOrb, hNsq, hW, hrY, le_trans ?_ hLa, hNm, hL1, le_trans ?_ hDp, hcS, le_trans ?_ ha⟩
  · unfold tableLineDegreeFive.La
    linarith [mul_nonneg hd (mul_nonneg (sq_nonneg ((orbitWindowCount r de h x : ℕ) : ℝ)) hlog)]
  · linarith [mul_nonneg hd (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) TT.card)
      (sq_nonneg ((m + 1 : ℕ) : ℝ))) hlogb)]
  · have hX : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ 2 * (TT.card : ℝ) * ((p : ℝ) ^ goodG' r de h x) ^ 5 *
        ((cStar : ℝ) + ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp)) * Y := mul_nonneg (by positivity) hY0
    linarith [mul_nonneg hd hX]
end Formalism.MainNotions.Pf14
