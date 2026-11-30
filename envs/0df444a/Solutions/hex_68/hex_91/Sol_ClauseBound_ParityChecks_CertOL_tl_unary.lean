-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertOL.tl_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:38:39.130223+00:00
-- url     : https://prove2.me/submissions/355d68c4-59c9-4b83-bb93-23703949b6ab

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_27.hex_20.Def_ClauseBound_ParityChecks_CertPar
import Definitions.hex_a5.hex_a1.Def_ClauseBound_ParityChecks_CertNum
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Theorems.hex_45.hex_29.Thm_ClauseBound_ParityChecks_CertLib_QU_comp
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_a7.hex_0c.Thm_Groundwork_Prog_NetE_unary_sum_map
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_08.hex_94.Thm_PaddedDescent_F_Mark_Cert_mu_unary
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mu_unary



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertOL
open Groundwork Groundwork.Prog PaddedDescent.F PaddedDescent.F.Mark ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.EvalW ClauseBound.ParityChecks.CertLib ClauseBound.ParityChecks.CertPar
variable {α : Type} [Enc α]
namespace ClauseBound.ParityChecks.CertOL
theorem _root_.solution {g y i : α → ℕ} {Ls : α → List Fml} (hg : Unary g) (hL : PolyT Ls) (hy : PolyT y) (hi : PolyT i) :
    Unary fun x => tl (g x) (Ls x) (y x) (i x) :=
  unary_sum_map (f := fun x a => mu (g x) (Ls x) (y x) a a (i x))
    (Mark.Cert.mu_unary (PolyT.comp hg.poly PolyT.id'.fst) (PolyT.comp hL PolyT.id'.fst) (PolyT.comp hy PolyT.id'.fst) PolyT.id'.snd PolyT.id'.snd
      (PolyT.comp hi PolyT.id'.fst)) (PolyT.range hg)
end ClauseBound.ParityChecks.CertOL
