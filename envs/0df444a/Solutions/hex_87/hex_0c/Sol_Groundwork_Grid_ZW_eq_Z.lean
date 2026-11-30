-- Prove2me | solution 1 for Groundwork.Grid.ZW_eq_Z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:08:11.837308+00:00
-- url     : https://prove2.me/submissions/acaef087-0356-4d85-a878-85a92d8db546

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_07.hex_59.Def_StepMachines_Math_CutWord
import Definitions.hex_e6.hex_04.Def_StepMachines_Math_Digits
import Definitions.hex_da.hex_57.Def_StepMachines_Prog_Brute
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_8a.hex_0d.Def_StepMachines_Math_SideCodes
import Theorems.hex_ac.hex_44.Thm_Groundwork_Code_bijOn_enc
import Theorems.hex_bc.hex_16.Thm_Groundwork_Grid_bitsC_full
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
import Theorems.hex_6e.hex_c3.Thm_Groundwork_sum_tuples_map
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
open Groundwork Groundwork.Grid
open Finset
namespace Groundwork.Grid
theorem _root_.solution {K : ℕ} (n : ℕ) (Rm : Inst (Fin K) (List Bool)) (d : Bits n) : Inst.ZW n [] Rm = (instW n Rm).Z d := by
  unfold Inst.ZW Inst.Z labellings
  have hb : Set.BijOn (bitsC n).enc (univ : Finset (Bits n)) (words n) := by
    have := (bitsC n).bijOn_enc
    rwa [bitsC_full] at this
  rw [sum_tuples_map (fun p : Fin K × Fin K => p.1 < p.2) (T := fun _ => words n)
    (T' := fun _ => (univ : Finset (Bits n))) [] d (fun _ => (bitsC n).enc) (fun _ _ => hb)]
  refine sum_congr rfl fun Λ _ => prod_congr rfl fun v _ => ?_
  unfold instW
  congr 1
  funext u
  unfold star pr
  by_cases h : u = v
  · subst h; simp
  · have : min v u < max v u := min_lt_max.2 (Ne.symm h)
    simp [h, this]
end Groundwork.Grid
