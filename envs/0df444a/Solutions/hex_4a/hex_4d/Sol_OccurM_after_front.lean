-- Prove2me | solution 1 for OccurM.after_front
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:16:18.020774+00:00
-- url     : https://prove2.me/submissions/207dfea0-e8d1-4697-a544-c6c1d8bb4f44

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_fe.Def_OccurM_TiedDefs
import Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
import Definitions.hex_c5.hex_d2.Def_OccurM_Prep
import Definitions.hex_8f.hex_5d.Def_OccurM_Arith
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_9a.hex_52.Def_VariableBound_Paper_Rename_Code
import Definitions.hex_fc.hex_7f.Def_VariableBound_Paper_Rename_Cert
import Definitions.hex_b1.hex_07.Def_OccurM_Top
import Theorems.hex_0b.hex_19.Thm_OccurM_rate_ren
import Theorems.hex_a0.hex_e1.Thm_CountKSatRate_stPaddedW
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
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
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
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
import Theorems.hex_02.hex_67.Thm_OccurM_one_le_expClauses
import Theorems.hex_4a.hex_1e.Thm_OccurM_steps_le
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_f3.hex_fb.Thm_VariableBound_Rename_allOccur_ren
import Theorems.hex_f8.hex_2a.Thm_VariableBound_Rename_isKCNF_ren
import Theorems.hex_1a.hex_cb.Thm_VariableBound_Rename_length_ren
import Theorems.hex_ed.hex_be.Thm_VariableBound_Rename_numSat_ren
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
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
open OccurM
open Groundwork PaddedDescent PaddedDescent.F ClauseBound.Alg ClauseBound.Gen Turing MainTheoremForms ClausesOccur VariableBound.Rename
open Sat3 (CNF)
variable {Idx : Type} [Enc Idx] {S : Solver Idx} {pick : U → U × Idx} {α : ℝ}
namespace OccurM
theorem _root_.solution (h0 : 0 ≤ α) (h1 : α ≤ 1) (hT : GeneralPieces.Tied.TopM S pick (SatM.rPow α))
    (code : ∀ (_ : ℕ) {N : ℕ}, CNF N → List Bool) {front : List Bool → List Bool} (hfront : PolyT front)
    (hcode : ∀ (k N : ℕ) (φ : CNF N), 1 ≤ k → SatK.IsKCNF k φ → front (code k φ) = SatM.enc k (ren φ))
    (hlen : ∀ (k N : ℕ) (φ : CNF N), 1 ≤ (code k φ).length) :
    PolyT (fun p : List Bool × U => AM S pick (front p.1, p.2)) ∧ PolyT (fun x => eM S pick (front x)) ∧
    (∀ (k N : ℕ) (φ : CNF N), 1 ≤ k → 1 ≤ φ.length → SatK.IsKCNF k φ → ∀ pad : U, 2 ^ eM S pick (front (code k φ)) ≤ pad.length →
      AM S pick (front (code k φ), pad) = SatK.binary (numOcc φ) (numSatOcc φ)) ∧
    (∃ G : ℕ, ∀ (k N : ℕ) (φ : CNF N), 1 ≤ k → 2 ≤ φ.length → SatK.IsKCNF k φ → (eM S pick (front (code k φ)) : ℝ) ≤ G * expClauses α k φ.length) ∧
    ∃ (M : TM2ComputableAux Bool Bool) (q C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      (∀ x : List Bool, Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
        (some ((AM S pick (front x, pad (eM S pick (front x)))).map M.outputAlphabet.invFun)) (q * (x.length + 2 ^ eM S pick (front x) + 1) ^ q))) ∧
      ∀ (k N : ℕ) (φ : CNF N), 1 ≤ k → SatK.IsKCNF k φ → 2 ≤ φ.length →
        Nonempty (TM2OutputsInTime M.tm ((code k φ).map M.inputAlphabet.invFun)
          (some ((SatK.binary (numOcc φ) (numSatOcc φ)).map M.outputAlphabet.invFun)) (timeClauses α C k φ.length + C * (code k φ).length ^ C)) := by
  have hA : PolyT (fun p : List Bool × U => AM S pick (front p.1, p.2)) := hT.poly_A.comp ((hfront.comp PolyT.id'.fst).prodMk PolyT.id'.snd)
  have he : PolyT (fun x => eM S pick (front x)) := hT.poly_e.comp hfront
  have hc : ∀ (k N : ℕ) (φ : CNF N), 1 ≤ k → 1 ≤ φ.length → SatK.IsKCNF k φ → ∀ pad : U, 2 ^ eM S pick (front (code k φ)) ≤ pad.length →
      AM S pick (front (code k φ), pad) = SatK.binary (numOcc φ) (numSatOcc φ) := by
    intro k N φ hk hm hφ pad hp
    rw [hcode k N φ hk hφ] at hp ⊢
    rw [hT.correct k _ (ren φ) hk (by rw [length_ren]; exact hm) (isKCNF_ren φ hφ) (allOccur_ren φ) pad hp, numSat_ren]
  obtain ⟨G, hG⟩ := hT.rate
  have hr : ∀ (k N : ℕ) (φ : CNF N), 1 ≤ k → 2 ≤ φ.length → SatK.IsKCNF k φ → (eM S pick (front (code k φ)) : ℝ) ≤ G * expClauses α k φ.length := by
    intro k N φ hk hm hφ
    rw [hcode k N φ hk hφ]
    exact rate_ren h0 hG φ hk hm hφ
  obtain ⟨M, q, hfin, hM⟩ := CountKSatRate.stPaddedW (fun x => eM S pick (front x)) (fun p => AM S pick (front p.1, p.2)) he hA
  refine ⟨hA, he, hc, ⟨G, hr⟩, M, q, stepsC q G, hfin, hM, fun k N φ hk hφ hm => ?_⟩
  have hx := hM (code k φ)
  simp only [hc k N φ hk (by omega) hφ (pad (eM S pick (front (code k φ)))) (by simp [pad])] at hx
  obtain ⟨ev⟩ := hx
  exact ⟨⟨ev.toEvalsTo, ev.steps_le_m.trans (steps_le q G (hr k N φ hk hm hφ) (one_le_expClauses h0 h1 hk hm) (hlen k N φ))⟩⟩
end OccurM
