-- Prove2me | solution 1 for ThreeSum.TernarySignedReduction.shiftOne_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:39:37.128192+00:00
-- url     : https://prove2.me/submissions/f942e9e3-6950-4690-94b7-13d97c336454

import Definitions.hex_84.hex_26.Def_Submission_ThreeSum_TernarySignedDigits
import Mathlib.Data.ZMod.Basic
import Definitions.hex_ae.hex_ec.Def_Submission_ThreeSum_TernarySignedReduction
import Theorems.hex_18.hex_6d.Thm_ThreeSum_TernarySignedReduction_shiftOne_cast

set_option autoImplicit false
open ThreeSum ThreeSum.TernarySignedReduction
open TernarySignedDigits Finset
namespace ThreeSum.TernarySignedReduction
theorem _root_.solution {U b J : ℕ} {x : ℤ} (hx : |x| ≤ (U : ℤ)) (hcap : 4*U<b^J) :
    shiftOne U x<b^J := by
  have hu := (abs_le.mp hx).2
  have hh : (4 : ℤ)*U < (b^J : ℕ) := by exact_mod_cast hcap
  have hU : (0 : ℤ) ≤ U := Int.natCast_nonneg U
  have hc := shiftOne_cast hx
  exact_mod_cast (by omega : (shiftOne U x : ℤ)<(b^J : ℕ))
end ThreeSum.TernarySignedReduction
