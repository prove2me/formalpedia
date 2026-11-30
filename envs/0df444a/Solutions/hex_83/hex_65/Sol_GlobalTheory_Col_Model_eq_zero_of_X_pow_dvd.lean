-- Prove2me | solution 1 for GlobalTheory.Col.Model.eq_zero_of_X_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:48:28.268791+00:00
-- url     : https://prove2.me/submissions/fd8fa8ed-64bb-4137-b7a7-00964fbb4514

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
namespace GlobalTheory.Col.Model
theorem _root_.solution (f : PowerSeries R) (h : ∀ n, X ^ n ∣ f) : f = 0 := by
  ext n
  exact (X_pow_dvd_iff.1 (h (n + 1))) n (Nat.lt_succ_self n)
end GlobalTheory.Col.Model
