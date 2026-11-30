-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialG_le_lpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:55:49.959637+00:00
-- url     : https://prove2.me/submissions/e8b0d8f8-9d48-4726-82f2-2a0f6a65dc02

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Theorems.hex_92.hex_63.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_apply_le_lpNorm


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    {t : ℕ} (hp : 1 ≤ p) (hdelta : 0 ≤ data.delta)
    (hxi : ∀ i ≤ t, data.xi i = 1 ∨ data.xi i = -1)
    (hres : ResistingMaximumAt data t) (x : Point d) :
    data.partialG t x ≤ lpNorm p x := by
  obtain ⟨i, hit, hiEq⟩ := (hres x).2
  rw [hiEq]
  have hcoord := norm_apply_le_lpNorm hp x (data.sigma i)
  rcases hxi i hit with hxiI | hxiI <;> rw [hxiI] <;> norm_num
  · nlinarith [le_abs_self (x (data.sigma i)),
      mul_nonneg (Nat.cast_nonneg i) hdelta]
  · nlinarith [neg_le_abs (x (data.sigma i)),
      mul_nonneg (Nat.cast_nonneg i) hdelta]
end V7.Stage5AboveTwoLowerS5A2Envelope
