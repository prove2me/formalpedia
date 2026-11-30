-- Prove2me | solution 1 for GlobalTheory.PicDiv.constantCoeff_hasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:12:04.502063+00:00
-- url     : https://prove2.me/submissions/8f8c4664-c620-4ffc-8e01-6f7e9a6d379e

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Theorems.hex_f2.hex_52.Thm_GlobalTheory_PicDiv_coeff_hasse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]
namespace GlobalTheory.PicDiv
theorem _root_.solution (l : ℕ) (φ : PowerSeries R) :
    PowerSeries.constantCoeff (hasse l φ) = PowerSeries.coeff l φ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hasse]; simp
end GlobalTheory.PicDiv
