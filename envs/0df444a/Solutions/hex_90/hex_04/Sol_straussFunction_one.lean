-- Prove2me | solution 1 for straussFunction_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:53:37.734966+00:00
-- url     : https://prove2.me/submissions/9748b14b-7bd7-4919-a085-b40e49d860ad

import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_56.hex_eb.Def_Polychromatic_LovaszFunction
import Theorems.hex_91.hex_4c.Thm_straussFunction_zero
import Theorems.hex_7f.hex_ee.Thm_straussFunction_le_of_forall
import Theorems.hex_dd.hex_32.Thm_straussFunction_pos
import Theorems.hex_78.hex_17.Thm_hasPolychromColouring_fin_of_le
import Theorems.hex_0d.hex_b6.Thm_hasPolychromColouring_neg
import Theorems.hex_1d.hex_66.Thm_hasPolychromColouring_univ
import Theorems.hex_84.hex_a1.Thm_mBound_ne_zero
import Theorems.hex_db.hex_04.Thm_mBound_one
import Theorems.hex_f0.hex_d5.Thm_mBound_pos
import Theorems.hex_1c.hex_ad.Thm_mBound_zero
import Theorems.hex_46.hex_97.Thm_one_le_polychromNumber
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

set_option autoImplicit true
open Finset
theorem _root_.solution : straussFunction 1 = 1 := by
  apply le_antisymm
  · apply straussFunction_le_of_forall
    intro S hS
    apply hasPolychromColouring_fin_of_le (by simp)
    apply one_le_polychromNumber
    rwa [← card_pos]
  · exact straussFunction_pos (by simp)
