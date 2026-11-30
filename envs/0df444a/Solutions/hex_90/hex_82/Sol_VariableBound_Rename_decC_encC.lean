-- Prove2me | solution 1 for VariableBound.Rename.decC_encC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:53:35.941139+00:00
-- url     : https://prove2.me/submissions/33febcb7-d621-470f-91f0-647697bb4ccb

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_a0.hex_ad.Def_VariableBound_Paper_Rename_Math
import Definitions.hex_9a.hex_52.Def_VariableBound_Paper_Rename_Code
import Definitions.hex_fc.hex_7f.Def_VariableBound_Paper_Rename_Cert
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_74.hex_2c.Def_VariableBound_Paper_Rename_Compact
import Theorems.hex_dd.hex_a7.Thm_VariableBound_Rename_takeWhile_ones
import Theorems.hex_50.hex_99.Thm_VariableBound_Rename_dropWhile_ones
import Theorems.hex_0d.hex_c3.Thm_VariableBound_Rename_clausesOf_bodyOf
import Theorems.hex_f0.hex_db.Thm_ClauseBound_Alg_Decode_kOf_ones
import Theorems.hex_98.hex_f8.Thm_ClauseBound_Alg_Decode_restOf_ones
import Theorems.hex_e7.hex_71.Thm_Groundwork_DecodeK_decK_enc
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length



set_option autoImplicit false
section
section
open VariableBound VariableBound.Rename
open Groundwork Groundwork.Prog Groundwork.Decode PaddedDescent.F ClauseBound.Alg MainTheoremForms
open Groundwork.DecodeK (clauseDec decK decK_enc)
open Sat3 (CNF)
namespace VariableBound.Rename
theorem _root_.solution {k N : ℕ} (hk : 1 ≤ k) {φ : CNF N} (hφ : ∀ C ∈ φ, C.length ≤ k) : decC (encC k φ) = toN φ := by
  have e : encC k φ = List.replicate k true ++ false :: (List.replicate (Nat.log2 (2 * N) + 1) true ++ false :: bodyOf k φ) := rfl
  rw [decC, e, Decode.kOf_ones, Decode.restOf_ones, takeWhile_ones, dropWhile_ones, List.length_replicate]
  exact clausesOf_bodyOf hk hφ
end VariableBound.Rename
