-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:40.406548+00:00
-- url     : https://prove2.me/submissions/ddf0bc64-ceae-4e7f-8503-00b36df457e4

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UpSplit
theorem _root_.solution (p : ℕ) (f B : ℕ → K) (hB : ∀ i, p ∣ i → B i = 0) (r : ℕ) :
    cmul (vp p f) B (p * r) = 0 := by
  unfold cmul
  apply sum_eq_zero
  intro i hi
  have hi' : i ≤ p * r := Nat.lt_succ_iff.mp (mem_range.mp hi)
  by_cases hpi : p ∣ i
  · have : p ∣ p * r - i := Nat.dvd_sub (dvd_mul_right p r) hpi
    simp [hB _ this]
  · simp [vp, hpi]
end GlobalTheory.KummerEisensteinGalois.UpSplit
