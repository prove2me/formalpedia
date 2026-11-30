-- Prove2me | solution 1 for ThreeSum.LightPolynomialProductCheck.flag_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:14:40.511631+00:00
-- url     : https://prove2.me/submissions/d2f493f5-7f2b-4c47-a1a3-8209f1b1ec0d

import Definitions.hex_f3.hex_50.Def_Submission_ThreeSum_LightPolynomialCoefficient
import Definitions.hex_73.hex_df.Def_Submission_ThreeSum_LightPolynomialProductCheck
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_bf.hex_62.Thm_ThreeSum_LightPolynomialCoefficient_raw_zero
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightPolynomialCoefficient.raw_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightPolynomialProductCheck
open Light
set_option maxHeartbeats 2000000
attribute [local instance] ThreeSum.LightPolynomialProductCheck._p2m_local_instance_3bb6a27167_6
namespace ThreeSum.LightPolynomialProductCheck
theorem _root_.solution (p : ℕ) (f g expected : ℕ → ℕ) (n m : ℕ) :
    flag p f g expected n m 0=1 := by simp [flag,Valid]
end ThreeSum.LightPolynomialProductCheck
