-- Prove2me | solution 1 for AME125.certs_ok
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:19:19.412797+00:00
-- url     : https://prove2.me/submissions/7d6b4d4d-4adb-47d3-a04f-97dc59a108f2

module
public import Definitions.hex_e9.hex_03.Def_AME125_Data
public import Definitions.hex_e6.hex_88.Def_AME125_GraphState
public import Definitions.hex_a7.hex_2b.Def_AME125_Certificate
public import Theorems.hex_a1.hex_98.Thm_AME125_certs0_ok
public import Theorems.hex_96.hex_b6.Thm_AME125_certs1_ok
public import Theorems.hex_30.hex_dc.Thm_AME125_certs2_ok
public import Theorems.hex_28.hex_eb.Thm_AME125_certs3_ok
public import Theorems.hex_c7.hex_0d.Thm_AME125_certs4_ok
public import Theorems.hex_39.hex_c6.Thm_AME125_certs5_ok
public import Theorems.hex_cc.hex_8d.Thm_AME125_certs6_ok
public import Theorems.hex_75.hex_07.Thm_AME125_certs7_ok
public import Theorems.hex_d7.hex_b7.Thm_AME125_certs8_ok
public import Theorems.hex_45.hex_8a.Thm_AME125_certs9_ok
public import Theorems.hex_c1.hex_b1.Thm_OpenQuantumProblem35_card_config
public import Theorems.hex_c7.hex_59.Thm_OpenQuantumProblem35_combineFirst_leftIndex
public import Theorems.hex_0f.hex_01.Thm_OpenQuantumProblem35_combineFirst_rightIndex
public import Theorems.hex_65.hex_8d.Thm_OpenQuantumProblem35_diagonalState_apply
public import Theorems.hex_85.hex_49.Thm_OpenQuantumProblem35_mkStateVector_apply
public import Theorems.hex_f9.hex_12.Thm_OpenQuantumProblem35_permuteState_apply
attribute [local simp] OpenQuantumProblem35.card_config
attribute [local simp] OpenQuantumProblem35.combineFirst_leftIndex
attribute [local simp] OpenQuantumProblem35.combineFirst_rightIndex
attribute [local simp] OpenQuantumProblem35.diagonalState_apply
attribute [local simp] OpenQuantumProblem35.mkStateVector_apply
attribute [local simp] OpenQuantumProblem35.permuteState_apply



set_option autoImplicit false
@[expose] public section
public section
open AME125
open scoped Matrix
namespace AME125
theorem _root_.solution : certs.all certOK = true := by
  simp only [certs, List.all_append, certs0_ok, certs1_ok, certs2_ok, certs3_ok, certs4_ok,
    certs5_ok, certs6_ok, certs7_ok, certs8_ok, certs9_ok, Bool.and_self]
end AME125
