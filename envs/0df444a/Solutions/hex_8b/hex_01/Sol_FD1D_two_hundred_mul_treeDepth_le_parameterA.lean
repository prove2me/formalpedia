-- Prove2me | solution 1 for FD1D.two_hundred_mul_treeDepth_le_parameterA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:18:16.426772+00:00
-- url     : https://prove2.me/submissions/d2f6da82-b40b-4c52-81ed-e57827bd41c1

import Definitions.hex_5c.hex_65.Def_FD1D_Basic
import Definitions.hex_84.hex_53.Def_FD1D_Parameters
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_d2.hex_22.Thm_FD1D_treeDepth_le_clog
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
attribute [local simp] FD1D.FiniteLaw.expect_const


attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.natFloor_parameterRatio

set_option autoImplicit true
open FD1D
noncomputable section
open Filter Asymptotics
namespace FD1D
theorem _root_.solution {m : ℕ}
    (hm : 1 ≤ m) :
    200 * treeDepth m ≤ parameterA m := by
  simpa [parameterA] using
    Nat.mul_le_mul_left 200 (treeDepth_le_clog hm)
end FD1D
