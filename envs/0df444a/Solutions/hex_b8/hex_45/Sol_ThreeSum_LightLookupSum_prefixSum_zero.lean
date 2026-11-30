-- Prove2me | solution 1 for ThreeSum.LightLookupSum.prefixSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:17:33.785288+00:00
-- url     : https://prove2.me/submissions/98e9e69c-d663-4745-bd25-b3fd4a968d42

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_f2.hex_69.Def_Submission_ThreeSum_LightLookupSum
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
open ThreeSum ThreeSum.LightLookupSum
open Light Finset
open scoped BigOperators
namespace ThreeSum.LightLookupSum
theorem _root_.solution (f key : ℕ → ℕ) : prefixSum f key 0 = 0 := by
  simp [prefixSum]
end ThreeSum.LightLookupSum
