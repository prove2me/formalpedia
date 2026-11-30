-- Prove2me | solution 1 for straussFunction_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:55:39.572617+00:00
-- url     : https://prove2.me/submissions/058af4e9-8f10-4f8e-a513-8611356e5f77

import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_56.hex_eb.Def_Polychromatic_LovaszFunction
import Theorems.hex_91.hex_4c.Thm_straussFunction_zero
import Theorems.hex_f0.hex_6a.Thm_straussFunction_le_of_forall_eq
import Theorems.hex_8d.hex_cd.Thm_le_straussFunction_self
import Theorems.hex_90.hex_04.Thm_straussFunction_one
import Theorems.hex_78.hex_17.Thm_hasPolychromColouring_fin_of_le
import Theorems.hex_0d.hex_b6.Thm_hasPolychromColouring_neg
import Theorems.hex_1d.hex_66.Thm_hasPolychromColouring_univ
import Theorems.hex_84.hex_a1.Thm_mBound_ne_zero
import Theorems.hex_db.hex_04.Thm_mBound_one
import Theorems.hex_f0.hex_d5.Thm_mBound_pos
import Theorems.hex_1c.hex_ad.Thm_mBound_zero
import Theorems.hex_9b.hex_a3.Thm_polychromNumber_eq_card_of_card_le_two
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

set_option autoImplicit true
open Finset
theorem _root_.solution : straussFunction 2 = 2 := by
  apply le_antisymm
  · apply straussFunction_le_of_forall_eq
    intro S hS
    apply hasPolychromColouring_fin_of_le (by simp)
    rw [polychromNumber_eq_card_of_card_le_two hS.le, hS]
  · exact le_straussFunction_self
