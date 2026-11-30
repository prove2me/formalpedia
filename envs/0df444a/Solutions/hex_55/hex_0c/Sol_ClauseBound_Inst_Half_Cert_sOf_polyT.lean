-- Prove2me | solution 1 for ClauseBound.Inst.Half.Cert.sOf_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:35:38.676508+00:00
-- url     : https://prove2.me/submissions/aaa9a50e-5aea-4f24-8f4a-f645e6a137ae

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_cf.hex_6f.Def_ClauseBound_Inst_Half
import Definitions.hex_99.hex_eb.Def_ClauseBound_Inst_CertHalfPart
import Definitions.hex_5d.hex_6e.Def_ClauseBound_Inst_CertHalfTab
import Definitions.hex_9b.hex_fe.Def_ClauseBound_Inst_CertHalfSmall
import Definitions.hex_f9.hex_50.Def_ClauseBound_Inst_CertHalf
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.mul



set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half ClauseBound.Inst.Half.Cert
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Inst.Rec
variable {α : Type} [Enc α]
namespace ClauseBound.Inst.Half.Cert
theorem _root_.solution {h i : α → ℕ} (hh : PolyT h) (hi : PolyT i) : PolyT fun x => sOf (h x) (i x) :=
  PolyT.subZ (PolyT.natCast (PolyT.min' hi (PolyT.mul (PolyT.const 4) hh))) (PolyT.mulZ (PolyT.const 2) (PolyT.natCast hh))
end ClauseBound.Inst.Half.Cert
