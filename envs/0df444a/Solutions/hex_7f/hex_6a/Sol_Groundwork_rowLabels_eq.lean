-- Prove2me | solution 1 for Groundwork.rowLabels_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:07:41.058335+00:00
-- url     : https://prove2.me/submissions/019ccdfa-b65e-4977-a63a-4a2e890f0148

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0d.hex_26.Def_StepMachines_Prog_GridDefs
import Definitions.hex_35.hex_4d.Def_StepMachines_Math_CodeMore
import Definitions.hex_ac.hex_9c.Def_StepMachines_Math_Sparse
import Theorems.hex_23.hex_9f.Thm_Groundwork_card_eq_add_card_ne
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit



set_option autoImplicit false
section
section
open Groundwork
open Finset
open Groundwork.Prog (tb capW)
namespace Groundwork
theorem _root_.solution {n i : ℕ} (h : i ≤ n) : rowLabels n i = sparseLab (true, true) n (n - i) := by
  ext β
  have key : ∀ a b : ℕ, a + b = n → (i ≤ a ↔ b ≤ n - i) := by omega
  simp only [rowLabels, sparseLab, mem_filter, mem_univ, true_and]
  apply key
  unfold singlets
  convert card_eq_add_card_ne (true, true) β
end Groundwork
