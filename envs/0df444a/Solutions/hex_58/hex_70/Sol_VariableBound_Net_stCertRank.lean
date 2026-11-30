-- Prove2me | solution 1 for VariableBound.Net.stCertRank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T09:59:53.28387+00:00
-- url     : https://prove2.me/submissions/7fcf1b09-774c-4f81-b04d-117fec27769e

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_7c.hex_a4.Def_VariableBound_Net_Rank
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_ce.hex_a3.Def_VariableBound_Net_CertRank
import Theorems.hex_ff.hex_0c.Thm_VariableBound_Net_CertRank_rank_polyT
import Theorems.hex_44.hex_7f.Thm_VariableBound_Net_CertRank_choose_min
import Theorems.hex_44.hex_7e.Thm_ClauseBound_Alg_CertGridG_unary_min_right
import Theorems.hex_16.hex_f0.Thm_ClauseBound_ParityChecks_CertLib_choose_polyT
import Theorems.hex_15.hex_c5.Thm_ClauseBound_ParityChecks_CertLib_clog_unary
import Theorems.hex_f2.hex_94.Thm_ClauseBound_ParityChecks_CertLib_unary_min_right
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
attribute [local fun_prop] Groundwork.PolyT.const



set_option autoImplicit false
section
section
open VariableBound VariableBound.Net
open Groundwork PaddedDescent.F ClauseBound.ParityChecks.CertLib
open CertRank
namespace VariableBound.Net
theorem _root_.solution : StCertRank := by
  refine ⟨fun α _ t μ ht hμ => choose_polyT ht.poly hμ, rank_polyT, fun α _ t μ ht hμ => ?_⟩
  have h1 : Unary fun x => min (μ x) (t x + 1) := unary_min_right hμ (ht.add (Unary.const 1))
  have h2 : PolyT fun x => (t x).choose (min (μ x) (t x + 1)) := choose_polyT ht.poly h1
  unfold cw
  exact clog_unary (h2.congr fun x => choose_min _ _)
end VariableBound.Net
