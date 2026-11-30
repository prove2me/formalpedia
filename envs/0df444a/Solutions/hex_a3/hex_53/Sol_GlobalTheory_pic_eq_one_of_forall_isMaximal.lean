-- Prove2me | solution 1 for GlobalTheory.pic_eq_one_of_forall_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:34:08.819454+00:00
-- url     : https://prove2.me/submissions/23b0d1bb-bcb7-458a-86ab-aa740a1d0ec2

import Mathlib
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximal
import Theorems.hex_b5.hex_95.Thm_GlobalTheory_free_of_invertible_of_forall_isMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PrimeSpectrum
open GlobalTheory
variable {R : Type} [CommRing R]
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R], (∀ P : Ideal R, P.IsPrime → P.IsMaximal) →
      ∀ c : CommRing.Pic R, c = 1 := by
  intro R _ hR c
  have : Subsingleton (CommRing.Pic R) := CommRing.Pic.subsingleton_iff.mpr
    fun M _ _ hM => free_of_invertible_of_forall_isMaximal hR M hM
  exact Subsingleton.elim _ _
end GlobalTheory
