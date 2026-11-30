-- Prove2me | solution 1 for CountKSatRate.Cert.nK_unary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:34:53.703695+00:00
-- url     : https://prove2.me/submissions/d0e45b9f-7a5b-4a24-a6cf-1aead6aeb0f3

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_3b.Def_CountKSatRate_Interfaces
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_b5.hex_0e.Def_PaddedDescent_F_CertA
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_46.hex_c9.Def_PaddedDescent_Col_CertG
import Definitions.hex_92.hex_6d.Def_PaddedDescent_F_CertSide
import Definitions.hex_fb.hex_b4.Def_PaddedDescent_F_CertGrid
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Theorems.hex_71.hex_78.Thm_CountKSatRate_Cert_decU_pad_polyT
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
attribute [local fun_prop] Groundwork.PolyT.fst



set_option autoImplicit false
section
section
open CountKSatRate
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop
open WidthK (theta)
open Cert
namespace CountKSatRate
namespace Cert
theorem _root_.solution (k : ℕ) : Unary fun p : List Bool × U => nK k p.1 := Unary.of_length (decU_pad_polyT k).fst
end Cert
end CountKSatRate
