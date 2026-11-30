-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertNum.numR_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:28:30.217252+00:00
-- url     : https://prove2.me/submissions/689c3581-70ad-4892-81b9-b3c2b7134127

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_a5.hex_a1.Def_ClauseBound_ParityChecks_CertNum
import Theorems.hex_45.hex_29.Thm_ClauseBound_ParityChecks_CertLib_QU_comp
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_20.hex_b8.Thm_Groundwork_PolyT_pow_unary
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertNum
open Groundwork PaddedDescent.F ClauseBound.Alg.CertGridG ClauseBound.ParityChecks.CertLib
variable {α : Type} [Enc α]
namespace ClauseBound.ParityChecks.CertNum
theorem _root_.solution {m nb r : α → ℕ} {Ls : α → List Chk} {cur : α → Chk} {e : α → ℕ} (hm : Unary m) (hnb : Unary nb) (hr : Unary r) (hL : PolyT Ls)
    (hc : PolyT cur) (he : Unary e) :
    PolyT fun x => ((Ls x).map fun L => 2 ^ L.length * nb x ^ m x).sum + 2 ^ (cur x).length * nb x ^ e x * (nb x + 1) ^ (m x - e x) +
      (r x - 1 - (Ls x).length) * (nb x + 1) ^ m x := by
  have hn1 : PolyT fun x => nb x + 1 := PolyT.add hnb.poly (PolyT.const 1)
  have h1 : PolyT fun p : α × Chk => 2 ^ p.2.length * nb p.1 ^ m p.1 :=
    PolyT.mul (PolyT.pow_unary (PolyT.const 2) (Unary.of_length PolyT.id'.snd))
      (PolyT.pow_unary (PolyT.comp hnb.poly PolyT.id'.fst) (hm.comp PolyT.id'.fst))
  have h2 : PolyT fun x => (Ls x).map fun L => 2 ^ L.length * nb x ^ m x := PolyT.map h1 hL
  have t2 : PolyT fun x => 2 ^ (cur x).length * nb x ^ e x * (nb x + 1) ^ (m x - e x) :=
    PolyT.mul (PolyT.mul (PolyT.pow_unary (PolyT.const 2) (Unary.of_length hc)) (PolyT.pow_unary hnb.poly he)) (PolyT.pow_unary hn1 (unary_sub hm he.poly))
  have t3 : PolyT fun x => (r x - 1 - (Ls x).length) * (nb x + 1) ^ m x :=
    PolyT.mul (PolyT.sub (PolyT.sub hr.poly (PolyT.const 1)) (PolyT.length hL)) (PolyT.pow_unary hn1 hm)
  exact PolyT.add (PolyT.add (PolyT.sum h2) t2) t3
end ClauseBound.ParityChecks.CertNum
