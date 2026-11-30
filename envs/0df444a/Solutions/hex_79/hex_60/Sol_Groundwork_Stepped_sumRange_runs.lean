-- Prove2me | solution 1 for Groundwork.Stepped.sumRange_runs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T15:55:54.135772+00:00
-- url     : https://prove2.me/submissions/b0abb5ea-172a-44a0-91b1-1ab6506c949f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_f5.Def_StepMachines_Prog_Stepped
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Range
import Definitions.hex_70.hex_b4.Def_StepMachines_Prog_Range
import Theorems.hex_42.hex_0e.Thm_Groundwork_Stepped_foldRange_runs
import Theorems.hex_75.hex_1b.Thm_Groundwork_Stepped_foldl_add
import Theorems.hex_24.hex_4f.Thm_Groundwork_Stepped_natAbs_sum_le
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
open Groundwork Groundwork.Stepped
open Finset
variable {α β γ : Type}
namespace Groundwork.Stepped
theorem _root_.solution [HasSize α] {N : α → ℕ} {M : Stepped (α × ℕ) ℤ} {a : α} (t : ℕ → ℕ) (v : ℕ → ℤ)
    (V Sm : ℕ) (hM : ∀ y < N a, M.Runs (a, y) (t y) Sm (v y)) (hV : ∀ y < N a, (v y).natAbs ≤ V) :
    (sumRange N M).Runs a (∑ y ∈ range (N a), (t y + 1)) (size a + size (N a) + (size (N a * V) + Sm) + 1)
      (∑ y ∈ range (N a), v y) := by
  rw [← foldl_add]
  refine foldRange_runs t v _ Sm hM fun k hk => ?_
  rw [show List.foldl (fun c y => addG c y (v y)) (zeroC a) (List.range k) = ∑ y ∈ range k, v y from foldl_add v k]
  have h1 := natAbs_sum_le v V k fun y hy => hV y (by omega)
  have h2 := Nat.size_le_size (h1.trans (Nat.mul_le_mul_right V hk))
  simp only [size_int, size_nat]; omega
end Groundwork.Stepped
