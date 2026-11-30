-- Prove2me | solution 1 for Groundwork.Prog.sideChk_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:26:55.576218+00:00
-- url     : https://prove2.me/submissions/6d9fcba0-7b53-4888-95c9-d88f995c047c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_69.hex_25.Def_StepMachines_Prog_Side
import Definitions.hex_8a.hex_10.Def_StepMachines_Prog_SideBasics
import Definitions.hex_6a.hex_a2.Def_StepMachines_Prog_GridCount
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Theorems.hex_40.hex_b0.Thm_Groundwork_Prog_all_pairs_iff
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


section
namespace Groundwork.Prog
open Finset Stepped
open Groundwork.Grid (he node c2 sideN sideCap)
private theorem all_range_fin (n : ℕ) (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ i : Fin n, p i = true := by
  rw [List.all_eq_true]
  exact ⟨fun h i => h i (List.mem_range.2 i.2), fun h i hi => h ⟨i, List.mem_range.1 hi⟩⟩
end Groundwork.Prog
set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog
open Finset Stepped
open Groundwork.Grid (he node c2 sideN sideCap)
namespace Groundwork.Prog
theorem _root_.solution {C : Type} {g : ℕ} {tr : Bool} {lam : C → ℕ} (x : (C × ℕ) × WQ) :
    sideChk g tr lam x = true ↔
      (∀ i : Fin g, (he g (lam x.1.1) x.2.2 i (node g tr x.2.1 i)).all (!·) = true) ∧
      ∀ q ∈ pairs (Fin g),
        he g (lam x.1.1) x.2.2 q.1 (node g tr x.2.1 q.2) = he g (lam x.1.1) x.2.2 q.2 (node g tr x.2.1 q.1) := by
  unfold sideChk
  rw [Bool.and_eq_true, all_range_fin,
    all_pairs_iff g fun i i' =>
      he g (lam x.1.1) x.2.2 i (node g tr x.2.1 i') == he g (lam x.1.1) x.2.2 i' (node g tr x.2.1 i)]
  simp only [beq_iff_eq]
end Groundwork.Prog
