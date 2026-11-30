-- Prove2me | solution 1 for ThreeSum.LightPolynomialCoefficient.raw_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:56:51.753991+00:00
-- url     : https://prove2.me/submissions/6a5c7c37-977d-4230-a308-9580925ed8f8

import Definitions.hex_11.hex_6c.Def_Submission_ThreeSum_LightRadixDigit
import Definitions.hex_f3.hex_50.Def_Submission_ThreeSum_LightPolynomialCoefficient
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast



set_option autoImplicit false
open ThreeSum ThreeSum.LightPolynomialCoefficient
open Light Finset
set_option maxHeartbeats 2000000
namespace ThreeSum.LightPolynomialCoefficient
theorem _root_.solution (f g : ℕ → ℕ) (m k : ℕ) : rawCoefficient f g 0 m k=0 := by
  simp [rawCoefficient]
end ThreeSum.LightPolynomialCoefficient
