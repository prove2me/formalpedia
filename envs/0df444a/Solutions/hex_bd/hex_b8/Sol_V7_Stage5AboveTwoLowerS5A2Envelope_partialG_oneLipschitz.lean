-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialG_oneLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:51:29.5118+00:00
-- url     : https://prove2.me/submissions/0f77f6d2-0f52-43bf-8411-a75cdb98394e

import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Theorems.hex_92.hex_63.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_apply_le_lpNorm


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    {t : ℕ} (hp : 1 ≤ p) (ht : t < T)
    (hsteps : ∀ s < T, (data.xi s = 1 ∨ data.xi s = -1) ∧
      ResistingMaximumAt data s) :
    IsOneLipschitz p (data.partialG t) := by
  intro x y
  obtain ⟨i, hit, hix⟩ := ((hsteps t ht).2 x).2
  obtain ⟨j, hjt, hjy⟩ := ((hsteps t ht).2 y).2
  have hiy := ((hsteps t ht).2 y).1 i hit
  have hjx := ((hsteps t ht).2 x).1 j hjt
  have hxi := (hsteps i (lt_of_le_of_lt hit ht)).1
  have hxj := (hsteps j (lt_of_le_of_lt hjt ht)).1
  have hcoordI := norm_apply_le_lpNorm hp (x - y) (data.sigma i)
  have hcoordJ := norm_apply_le_lpNorm hp (x - y) (data.sigma j)
  change |x (data.sigma i) - y (data.sigma i)| ≤ lpNorm p (x - y) at hcoordI
  change |x (data.sigma j) - y (data.sigma j)| ≤ lpNorm p (x - y) at hcoordJ
  have hupper : data.partialG t x - data.partialG t y ≤ lpNorm p (x - y) := by
    rw [hix]
    rcases hxi with hxi | hxi <;> rw [hxi] at hiy ⊢
    · norm_num at hiy ⊢
      linarith [le_abs_self (x (data.sigma i) - y (data.sigma i))]
    · norm_num at hiy ⊢
      linarith [neg_le_abs (x (data.sigma i) - y (data.sigma i))]
  have hlower : -(lpNorm p (x - y)) ≤
      data.partialG t x - data.partialG t y := by
    rw [hjy]
    rcases hxj with hxj | hxj <;> rw [hxj] at hjx ⊢
    · norm_num at hjx ⊢
      linarith [neg_le_abs (x (data.sigma j) - y (data.sigma j))]
    · norm_num at hjx ⊢
      linarith [le_abs_self (x (data.sigma j) - y (data.sigma j))]
  exact (abs_le.2 ⟨hlower, hupper⟩)
end V7.Stage5AboveTwoLowerS5A2Envelope
