-- Prove2me | solution 1 for TwoMachines.alt_runs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:10:58.09321+00:00
-- url     : https://prove2.me/submissions/0d5c7729-c885-4d7e-add1-67fc80fdaf48

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f4.hex_f8.Def_TwoMachines_Defs
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Definitions.hex_4d.hex_a1.Def_CircuitLowerBound_Tab_Sound
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_14.hex_15.Def_ToTuring_Closure_Cases
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Theorems.hex_8e.hex_4e.Thm_TwoMachines_alt_out_running
import Theorems.hex_3f.hex_0b.Thm_TwoMachines_alt_step_rep
import Theorems.hex_75.hex_73.Thm_TwoMachines_alt_init
import Theorems.hex_4b.hex_67.Thm_TwoMachines_exists_halt
import Theorems.hex_32.hex_2d.Thm_TwoMachines_eq_of_halted
import Theorems.hex_ed.hex_6e.Thm_TwoMachines_out_haltList
import Theorems.hex_dd.hex_29.Thm_TwoMachines_size_rep_le
import Theorems.hex_0f.hex_c8.Thm_CircuitLowerBound_Tab_Enc_step
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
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
import Theorems.hex_ad.hex_1c.Thm_Wrap_Outputs_mono
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.TM.update_withIO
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
open TwoMachines
open Turing Groundwork Wrap CircuitLowerBound.Tab
variable {M₁ M₂ : TM2ComputableAux Bool Bool}
namespace TwoMachines
theorem _root_.solution (K₁ : Coding M₁) (K₂ : Coding M₂) (pre₁ pre₂ post₁ post₂ : List Bool → List Bool) {x y₁ y₂ : List Bool} {t₁ t₂ : ℕ}
    (h₁ : Outputs M₁ (pre₁ x) y₁ t₁) (h₂ : Outputs M₂ (pre₂ x) y₂ t₂) (he : post₁ y₁ = post₂ y₂) :
    (alt K₁ K₂ pre₁ pre₂ post₁ post₂).Runs x (min t₁ t₂)
      (K₁.a * ((pre₁ x).length + 1) + K₁.a * min t₁ t₂ + (K₂.a * ((pre₂ x).length + 1) + K₂.a * min t₁ t₂)) (post₁ y₁) := by
  classical
  obtain ⟨n₁, hn₁, e₁⟩ := exists_halt h₁
  obtain ⟨n₂, hn₂, e₂⟩ := exists_halt h₂
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = start M₁ (pre₁ x) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = start M₂ (pre₂ x) := ⟨_, rfl⟩
  rw [← hc₁] at e₁
  rw [← hc₂] at e₂
  have hex : ∃ j, ((stay M₁)^[j] c₁).l = none ∨ ((stay M₂)^[j] c₂).l = none := ⟨n₁, Or.inl (by rw [e₁]; rfl)⟩
  obtain ⟨h, hh⟩ : ∃ h, h = Nat.find hex := ⟨_, rfl⟩
  have hspec : ((stay M₁)^[h] c₁).l = none ∨ ((stay M₂)^[h] c₂).l = none := hh ▸ Nat.find_spec hex
  have hmin : ∀ i < h, ((stay M₁)^[i] c₁).l ≠ none ∧ ((stay M₂)^[i] c₂).l ≠ none := fun i hi => by
    have := Nat.find_min hex (hh ▸ hi)
    exact not_or.1 this
  have hh₁ : h ≤ n₁ := hh ▸ Nat.find_min' hex (Or.inl (by rw [e₁]; rfl))
  have hh₂ : h ≤ n₂ := hh ▸ Nat.find_min' hex (Or.inr (by rw [e₂]; rfl))
  have hht : h ≤ min t₁ t₂ := le_min (hh₁.trans hn₁) (hh₂.trans hn₂)
  obtain ⟨S, hS⟩ : ∃ S, S = K₁.a * ((pre₁ x).length + 1) + K₁.a * min t₁ t₂ + (K₂.a * ((pre₂ x).length + 1) + K₂.a * min t₁ t₂) := ⟨_, rfl⟩
  rw [← hS]
  have hsize : ∀ i ≤ h, size ((K₁.rep ((stay M₁)^[i] c₁), K₂.rep ((stay M₂)^[i] c₂)) : Rep × Rep) ≤ S := fun i hi => by
    have a₁ := size_rep_le K₁ (pre₁ x) (hi.trans hht)
    have a₂ := size_rep_le K₂ (pre₂ x) (hi.trans hht)
    rw [← hc₁] at a₁
    rw [← hc₂] at a₂
    rw [hS]
    exact Nat.add_le_add a₁ a₂
  have hout : (alt K₁ K₂ pre₁ pre₂ post₁ post₂).out (K₁.rep ((stay M₁)^[h] c₁), K₂.rep ((stay M₂)^[h] c₂)) = some (post₁ y₁) := by
    by_cases g₁ : ((stay M₁)^[h] c₁).l = none
    · rw [eq_of_halted g₁ hh₁ e₁]
      simp only [alt, out_haltList]
    · have g₂ : ((stay M₂)^[h] c₂).l = none := hspec.resolve_left g₁
      rw [eq_of_halted g₂ hh₂ e₂]
      simp only [alt, K₁.out_running _ g₁, out_haltList, Option.map_some, he]
  have key : ∀ d i, i + d = h → (alt K₁ K₂ pre₁ pre₂ post₁ post₂).Reaches S (post₁ y₁) (K₁.rep ((stay M₁)^[i] c₁), K₂.rep ((stay M₂)^[i] c₂)) d := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have : i = h := by omega
      subst this
      exact .halt hout (hsize _ le_rfl)
    | succ d ih =>
      intro i hi
      obtain ⟨g₁, g₂⟩ := hmin i (by omega)
      refine .step (alt_out_running K₁ K₂ pre₁ pre₂ post₁ post₂ g₁ g₂) (hsize i (by omega)) ?_
      rw [alt_step_rep, ← Function.iterate_succ_apply' (stay M₁), ← Function.iterate_succ_apply' (stay M₂)]
      exact ih (i + 1) (by omega)
  have hr : (alt K₁ K₂ pre₁ pre₂ post₁ post₂).Runs x h S (post₁ y₁) := by
    unfold Stepped.Runs
    rw [alt_init, ← hc₁, ← hc₂]
    exact key h 0 (by omega)
  exact hr.mono hht le_rfl
end TwoMachines
