-- Prove2me | solution 1 for ThreeSum.LightTernaryInitialKeys.time_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:51:23.659787+00:00
-- url     : https://prove2.me/submissions/8fdbc496-4189-4709-bc89-9e5556dbab38

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Definitions.hex_12.hex_fe.Def_Submission_ThreeSum_LightTernaryInitialKeys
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
open ThreeSum ThreeSum.LightTernaryInitialKeys
open Light
set_option maxHeartbeats 2000000
namespace ThreeSum.LightTernaryInitialKeys
theorem _root_.solution (nB nC nO : ℕ) : time nB nC nO=13*(nB+nC+nO)+118 := by
  simp [time,fillTime]
  omega
end ThreeSum.LightTernaryInitialKeys
