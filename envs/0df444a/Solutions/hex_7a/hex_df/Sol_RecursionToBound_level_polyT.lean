-- Prove2me | solution 1 for RecursionToBound.level_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T08:21:11.713744+00:00
-- url     : https://prove2.me/submissions/0e05ee4c-605e-4bad-abd3-f439e49c0721

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4d.hex_c8.Def_RecursionToBound_Cert_Thresholds
import Definitions.hex_bb.hex_a8.Def_VariableBound_Cert_Top
import Definitions.hex_fa.hex_0f.Def_VariableBound_Net_CertEv
import Definitions.hex_4b.hex_5b.Def_UniformInK_Cert_Top
import Definitions.hex_eb.hex_82.Def_ClauseBound_TopN_Cert
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_16.hex_be.Def_PaddedDescent_F_CertEval
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e4.hex_6f.Def_RecursionToBound_Cert_Exponent
import Theorems.hex_c7.hex_14.Thm_RecursionToBound_nU_unary
import Theorems.hex_45.hex_29.Thm_ClauseBound_ParityChecks_CertLib_QU_comp
import Theorems.hex_0a.hex_dc.Thm_ClauseBound_TopN_Cert_root17_polyT
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_4b.hex_09.Thm_PaddedDescent_F_CertNet_nU
attribute [local fun_prop] ClauseBound.TopN.Cert.root17_polyT
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] PaddedDescent.F.CertNet.nU



set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Prog PaddedDescent PaddedDescent.F PaddedDescent.F.CertEval CountKSatRate ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.Cert ClauseBound.ParityChecks UniformInK UniformInK.CertTop VariableBound VariableBound.Net VariableBound.Net.CertEv VariableBound.CertTop SparsificationLemma
variable {α : Type} [Enc α]
variable {Idx : Type} [Enc Idx] (S : Solver Idx)
namespace RecursionToBound
theorem _root_.solution {pick : U → U × Idx} (hpick : PolyT pick) : PolyT fun x : List Bool => pick (root17 (nU x)) :=
  PolyT.comp hpick (root17_polyT nU_unary)
end RecursionToBound
