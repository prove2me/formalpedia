-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:59:30.918965+00:00
-- url     : https://prove2.me/submissions/e5009be8-a0e2-4b25-91f2-3277fe70c9d0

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
theorem _root_.solution (p : ℕ) (A g : ℕ → K) (hA : ∀ i, p ∣ i → A i = 0) (r : ℕ) :
    cmul A (vp p g) (p * r) = 0 := by
  unfold cmul
  apply sum_eq_zero
  intro i hi
  have hi' : i ≤ p * r := Nat.lt_succ_iff.mp (mem_range.mp hi)
  by_cases hpi : p ∣ i
  · simp [hA i hpi]
  · have : ¬ p ∣ p * r - i := by
      intro h
      apply hpi
      have := Nat.dvd_sub (dvd_mul_right p r) h
      rwa [Nat.sub_sub_self hi'] at this
    simp [vp, this]
end GlobalTheory.KummerEisensteinGalois.UpSplit
