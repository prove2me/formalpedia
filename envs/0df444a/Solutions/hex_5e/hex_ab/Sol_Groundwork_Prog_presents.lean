-- Prove2me | solution 1 for Groundwork.Prog.presents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:35:45.075194+00:00
-- url     : https://prove2.me/submissions/981532ab-ba30-4268-b8dc-a9e6fd82282d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_34.hex_94.Def_StepMachines_Prog_CountNet
import Definitions.hex_0c.hex_ff.Def_StepMachines_Math_SatArith
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Theorems.hex_dd.hex_1a.Thm_Groundwork_Prog_size_word
import Theorems.hex_de.hex_ce.Thm_Groundwork_Prog_size_fin
import Theorems.hex_30.hex_bc.Thm_Groundwork_Prog_size_boole
import Theorems.hex_8c.hex_63.Thm_Groundwork_Prog_capF_le
import Theorems.hex_43.hex_3d.Thm_Groundwork_Prog_Count_lab_wordNet
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_bf.hex_c2.Thm_Groundwork_Stepped_ofFun_runs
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
open Groundwork Groundwork.Prog
open Finset Groundwork.Prog.Count
namespace Groundwork.Prog
theorem _root_.solution {g k : ℕ} (hg : 0 < g) (φ : Fml) : (satP g k).Presents φ (wordNet g k φ) 1 (S₀ g k φ) where
  S_eq _ := rfl
  c_eq _ _ _ := rfl
  lab_eq a b _ := lab_wordNet a b
  W_runs a z hz := by
    refine (Stepped.ofFun_runs (wF g k) (φ, (a.val, z))).mono le_rfl ?_
    have h1 := size_fin a
    have h2 : size (wF g k (φ, (a.val, z))) ≤ 2 := size_boole _
    have h3 : z.length = mu g φ * k := hz
    simp only [size_prod, size_word, S₀, h3] at *
    omega
  f_runs a b z θ hab hz hθ := by
    refine (Stepped.ofFun_runs (fF g k) (φ, ((a.val, b.val), (z, θ)))).mono le_rfl ?_
    have h1 := size_fin a
    have h1' := size_fin b
    have h2 : size (fF g k (φ, ((a.val, b.val), (z, θ)))) ≤ 2 := by
      unfold fF
      split_ifs <;> simp
    have h3 : z.length = mu g φ * k := hz
    have h4 : θ.length = capF g k φ a.val b.val := hθ
    have h5 := capF_le (k := k) hg φ hab
    simp only [size_prod, size_word, S₀, h3, h4] at *
    omega
end Groundwork.Prog
