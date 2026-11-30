-- Prove2me | solution 1 for CountKSatRate.Cert.decU_pad_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T00:42:24.56931+00:00
-- url     : https://prove2.me/submissions/d2b38d75-f7fc-498b-983c-cc25f362fb46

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
import Theorems.hex_3b.hex_e5.Thm_CountKSat_stCertDecU
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f



set_option autoImplicit false
section
section
open CountKSatRate
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F PaddedDescent.F.CertTop
open WidthK (theta)
open Cert
namespace CountKSatRate
namespace Cert
theorem _root_.solution (k : ℕ) : PolyT fun p : List Bool × U => decU k p.1 := PolyT.comp (stCertDecU k) PolyT.id'.fst
end Cert
end CountKSatRate
