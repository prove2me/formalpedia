-- Prove2me | solution 1 for ClauseBound.ParityChecks.CertLib.factorial_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:27:13.199491+00:00
-- url     : https://prove2.me/submissions/39f23bb8-1217-4ea2-afcd-5a6b8cde8bf8

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d3.hex_90.Def_ClauseBound_ParityChecks_RunDefs
import Definitions.hex_1d.hex_27.Def_ClauseBound_Alg_CertGridG
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_2e.hex_da.Thm_PaddedDescent_F_prodL_eq
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.CertLib
open Groundwork PaddedDescent.F
variable {α : Type} [Enc α]
namespace ClauseBound.ParityChecks.CertLib
theorem _root_.solution {k : α → ℕ} (hk : Unary k) : PolyT fun x => (k x).factorial := by
  have h : PolyT fun x => (prodL (k x) fun i => ((i + 1 : ℕ) : ℤ)).toNat :=
    PolyT.toNat (prodL_polyT (f := fun _ i => ((i + 1 : ℕ) : ℤ)) hk (PolyT.natCast (PolyT.add PolyT.id'.snd (PolyT.const 1))))
  refine h.congr fun x => ?_
  rw [prodL_eq, ← Nat.cast_prod, Int.toNat_natCast, Finset.prod_range_add_one_eq_factorial]
end ClauseBound.ParityChecks.CertLib
