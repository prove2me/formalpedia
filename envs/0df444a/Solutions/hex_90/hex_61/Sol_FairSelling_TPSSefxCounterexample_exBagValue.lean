-- Prove2me | solution 1 for FairSelling.TPSSefxCounterexample.exBagValue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:38:48.810794+00:00
-- url     : https://prove2.me/submissions/acf62ad8-0e28-4adf-b9ee-b2bfe8b6433b

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_35.hex_7f.Def_RequestProject_TPSSefxExamples
import Theorems.hex_a9.hex_8f.Thm_FairSelling_TPSSefxCounterexample_exv_zero
import Theorems.hex_c7.hex_10.Thm_FairSelling_TPSSefxCounterexample_exv_one
import Theorems.hex_22.hex_03.Thm_FairSelling_TPSSefxCounterexample_exp_zero
import Theorems.hex_b6.hex_44.Thm_FairSelling_TPSSefxCounterexample_exp_one
import Theorems.hex_ef.hex_ec.Thm_FairSelling_TPSSefxCounterexample_sum01
attribute [local simp] FairSelling.TPSSefxCounterexample.exv_zero
attribute [local simp] FairSelling.TPSSefxCounterexample.exv_one
attribute [local simp] FairSelling.TPSSefxCounterexample.exp_zero
attribute [local simp] FairSelling.TPSSefxCounterexample.exp_one

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.TPSSefxCounterexample
namespace FairSelling.TPSSefxCounterexample
theorem _root_.solution : vbarSum exv exp {0, 1} = 36 := by
  unfold vbarSum vbar
  rw [sum01]
  norm_num [exv_zero, exv_one, exp_zero, exp_one]
end FairSelling.TPSSefxCounterexample
