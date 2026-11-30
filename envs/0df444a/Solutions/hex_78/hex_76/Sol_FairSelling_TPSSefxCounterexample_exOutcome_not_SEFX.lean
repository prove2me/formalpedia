-- Prove2me | solution 1 for FairSelling.TPSSefxCounterexample.exOutcome_not_SEFX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:42:41.851927+00:00
-- url     : https://prove2.me/submissions/e5461eb8-dbc6-4565-91c4-ee22a31b9b7f

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_35.hex_7f.Def_RequestProject_TPSSefxExamples
import Theorems.hex_56.hex_d6.Thm_FairSelling_TPSSefxCounterexample_exOutcome_not_epsSEFX
import Theorems.hex_b7.hex_a7.Thm_FairSelling_epsSEFX_zero_iff


set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.TPSSefxCounterexample
namespace FairSelling.TPSSefxCounterexample
theorem _root_.solution : ¬ SEFX exV exp exOutcome := by
  intro h
  exact exOutcome_not_epsSEFX 0 (epsSEFX_zero_iff.mpr h)
end FairSelling.TPSSefxCounterexample
