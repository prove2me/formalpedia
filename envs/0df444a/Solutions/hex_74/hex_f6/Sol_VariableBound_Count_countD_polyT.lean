-- Prove2me | solution 1 for VariableBound.Count.countD_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:09:33.396841+00:00
-- url     : https://prove2.me/submissions/72ee0ed3-3133-41ab-8776-26708b86da68

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0d.hex_90.Def_VariableBound_Count_Defs
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_8f.hex_78.Def_VariableBound_Count_Cert
import Theorems.hex_6c.hex_9e.Thm_VariableBound_Count_log_unary
import Theorems.hex_63.hex_35.Thm_VariableBound_Count_evX_polyT
import Theorems.hex_e6.hex_0f.Thm_VariableBound_Count_evF_polyT
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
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
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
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
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_c4.hex_6c.Thm_P2M_Groundwork_PolyT_cond__4c673073da15
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] P2M_Groundwork_PolyT_cond__4c673073da15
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
open VariableBound VariableBound.Count
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg AppVariables VariableBound.Net
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] {S : Solver Idx}
namespace VariableBound.Count
theorem _root_.solution (hEv : Net.StCertEvD) (hS : StCertSearchD) (hFam : Fld.StCertFamD) (hPar : StCertParam) (hP : S.Poly) {k n Δ : α → ℕ} {pad : α → U} {i : α → Idx}
    {ψ : α → Fml} (hk : Unary k) (hn : Unary n) (hΔ : Unary Δ) (hp : PolyT pad) (hi : PolyT i) (hψ : PolyT ψ) :
    PolyT fun x => countD S (k x) (pad x) (i x) (n x) (Δ x) (ψ x) := by
  have hm : Unary fun x => (ψ x).length := Unary.of_length hψ
  have hnb : Unary fun x => nbD (n x) (Δ x) := (hPar α n Δ n n n n hn hΔ hn hn hn hn).1
  have hβ : Unary fun x => beta (n x) (ψ x).length (nbD (n x) (Δ x)) := (hPar α n Δ _ n _ n hn hΔ hm hn hnb hn).2.1
  have hrb : Unary fun x => rbD (beta (n x) (ψ x).length (nbD (n x) (Δ x))) := (hPar α n Δ n _ n n hn hΔ hn hβ hn hn).2.2.1
  have htb : Unary fun x => tbD (ψ x).length (nbD (n x) (Δ x)) (rbD (beta (n x) (ψ x).length (nbD (n x) (Δ x)))) :=
    (hPar α n Δ _ n _ _ hn hΔ hm hn hnb hrb).2.2.2
  have hM : PolyT fun x => Mb (beta (n x) (ψ x).length (nbD (n x) (Δ x))) (rbD (beta (n x) (ψ x).length (nbD (n x) (Δ x)))) := by
    unfold Mb
    exact PolyT.sub (PolyT.add hrb.poly hβ.poly) (PolyT.const 1)
  have hfam : PolyT fun x => Fld.famD (ψ x).length (Nat.log 2 (nbD (n x) (Δ x))) := hFam α _ _ hm (log_unary hnb)
  have hX : PolyT fun p : α × List (List ℕ) => evX S (k p.1) (pad p.1) (i p.1) (n p.1) (Δ p.1) (nbD (n p.1) (Δ p.1))
      (Mb (beta (n p.1) (ψ p.1).length (nbD (n p.1) (Δ p.1))) (rbD (beta (n p.1) (ψ p.1).length (nbD (n p.1) (Δ p.1)))))
      (beta (n p.1) (ψ p.1).length (nbD (n p.1) (Δ p.1))) (ψ p.1, p.2) :=
    evX_polyT hEv hP (hk.comp PolyT.id'.fst) (hn.comp PolyT.id'.fst) (hΔ.comp PolyT.id'.fst) (hnb.comp PolyT.id'.fst).poly (PolyT.comp hM PolyT.id'.fst)
      (hβ.comp PolyT.id'.fst) (PolyT.comp hp PolyT.id'.fst) (PolyT.comp hi PolyT.id'.fst) (PolyT.prodMk (PolyT.comp hψ PolyT.id'.fst) PolyT.id'.snd)
  have hsearch := hS α pad (fun x L => evX S (k x) (pad x) (i x) (n x) (Δ x) (nbD (n x) (Δ x))
      (Mb (beta (n x) (ψ x).length (nbD (n x) (Δ x))) (rbD (beta (n x) (ψ x).length (nbD (n x) (Δ x)))))
      (beta (n x) (ψ x).length (nbD (n x) (Δ x))) (ψ x, L)) _ _ _ _ _ _ hp hX hfam hm hnb hβ hrb htb
  simp only [countD]
  exact PolyT.cond' (PolyT.decide_le hm.poly hnb.poly)
    (PolyT.toNat (evF_polyT hEv hP hk hn hΔ hnb.poly hM hp hi (PolyT.prodMk hψ (PolyT.const []))))
    (PolyT.toNat (evF_polyT hEv hP hk hn hΔ hnb.poly hM hp hi (PolyT.prodMk hψ hsearch)))
end VariableBound.Count
