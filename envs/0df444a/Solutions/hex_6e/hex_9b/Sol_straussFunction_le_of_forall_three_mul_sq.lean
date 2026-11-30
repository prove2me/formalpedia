-- Prove2me | solution 1 for straussFunction_le_of_forall_three_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:56:39.836713+00:00
-- url     : https://prove2.me/submissions/49f7332a-11fa-4491-8727-818699607d8c

import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_56.hex_eb.Def_Polychromatic_LovaszFunction
import Theorems.hex_91.hex_4c.Thm_straussFunction_zero
import Theorems.hex_7f.hex_ee.Thm_straussFunction_le_of_forall
import Theorems.hex_90.hex_04.Thm_straussFunction_one
import Theorems.hex_4e.hex_b8.Thm_straussFunction_two
import Theorems.hex_6e.hex_4b.Thm_exists_colouring_of_sq_le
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


attribute [local simp] straussFunction_zero
attribute [local simp] straussFunction_one
attribute [local simp] straussFunction_two

set_option autoImplicit true
open Finset
theorem _root_.solution {k : ℕ} :
    straussFunction k ≤ 3 * k ^ 2 := by
-- ANCHOR_END: straussFunction_le_of_forall_three_mul_sq
  obtain rfl | hk := eq_or_ne k 0
  · simp
  apply straussFunction_le_of_forall
  intro S hS
  exact exists_colouring_of_sq_le hk (S := S) hS
