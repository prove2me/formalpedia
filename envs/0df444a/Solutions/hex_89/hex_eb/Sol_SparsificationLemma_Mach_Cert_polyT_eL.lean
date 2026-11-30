-- Prove2me | solution 1 for SparsificationLemma.Mach.Cert.polyT_eL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:34:35.673911+00:00
-- url     : https://prove2.me/submissions/a781dbd5-6560-4aa8-89df-73153669c353

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_79.hex_93.Def_SparsificationLemma_Mach_Walk
import Definitions.hex_36.hex_9f.Def_UniformInK_Cert_Walk
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_77.hex_a7.Def_SparsificationLemma_Mach_Cert
import Theorems.hex_da.hex_47.Thm_SparsificationLemma_Mach_Cert_unary_sL
import Theorems.hex_88.hex_56.Thm_SparsificationLemma_Mach_Cert_unary_kL
import Theorems.hex_a3.hex_24.Thm_SparsificationLemma_Mach_Cert_polyT_dL
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_be.hex_1b.Thm_Groundwork_PolyT_div
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
import Theorems.hex_dc.hex_f5.Thm_Groundwork_Unary_of_length
import Theorems.hex_60.hex_ff.Thm_Groundwork_Unary_poly
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_6f.hex_03.Thm_P2M_Groundwork_PolyT_size__c8c8eb1b342f
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.div
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] P2M_Groundwork_PolyT_size__c8c8eb1b342f



set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Mach SparsificationLemma.Mach.Cert
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSat.Poly CountKSatRate CountKSatRate.Cert UniformInK PaddedDescent PaddedDescent.F ClauseBound.Alg
variable {α σ : Type} [Enc α]
namespace SparsificationLemma.Mach.Cert
theorem _root_.solution : PolyT eL := by
  have h1 : PolyT fun x : List Bool => 2 ^ sL x := pow_polyT (PolyT.const 2) unary_sL
  have h2 : PolyT fun x : List Bool => (dL x).1.length := (Unary.of_length polyT_dL.fst).poly
  have h3 : PolyT fun x : List Bool => Nat.size x.length := PolyT.size' (Unary.of_length PolyT.id').poly
  exact (((PolyT.div h2 h1).add unary_kL.poly).add ((PolyT.const 3).mul h3)).add (PolyT.const 9)
end SparsificationLemma.Mach.Cert
