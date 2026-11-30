-- Prove2me | solution 1 for straussFunction_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:46:44.022509+00:00
-- url     : https://prove2.me/submissions/0e1ae446-f29e-4a34-9244-dbd796c77cbd

import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_56.hex_eb.Def_Polychromatic_LovaszFunction
import Theorems.hex_0d.hex_b6.Thm_hasPolychromColouring_neg
import Theorems.hex_1d.hex_66.Thm_hasPolychromColouring_univ
import Theorems.hex_84.hex_a1.Thm_mBound_ne_zero
import Theorems.hex_db.hex_04.Thm_mBound_one
import Theorems.hex_f0.hex_d5.Thm_mBound_pos
import Theorems.hex_1c.hex_ad.Thm_mBound_zero
import Theorems.hex_1e.hex_b0.Thm_polychromNumber_pair
import Theorems.hex_91.hex_5e.Thm_polychromNumber_singleton
import Theorems.hex_ac.hex_59.Thm_polychromNumber_univ
attribute [local simp] hasPolychromColouring_neg
attribute [local simp] hasPolychromColouring_univ
attribute [local simp] mBound_ne_zero
attribute [local simp] mBound_one
attribute [local simp] mBound_pos
attribute [local simp] mBound_zero
attribute [local simp] polychromNumber_pair
attribute [local simp] polychromNumber_singleton
attribute [local simp] polychromNumber_univ



set_option autoImplicit true
open Finset
theorem _root_.solution : straussFunction 0 = 0 := by
  simp only [straussFunction, HasPolychromColouring, IsEmpty.exists_iff, imp_false, not_le,
    Nat.sInf_eq_zero, Set.mem_setOf_eq, not_lt_zero, forall_const, Set.eq_empty_iff_forall_notMem,
    not_forall, not_lt, false_or]
  intro n
  use Finset.Ico 0 n
  simp
