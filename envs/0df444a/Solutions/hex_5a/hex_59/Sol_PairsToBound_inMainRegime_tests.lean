-- Prove2me | solution 1 for PairsToBound.inMainRegime_tests
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:15:06.95751+00:00
-- url     : https://prove2.me/submissions/bac40f50-5544-4e39-8339-800287278569

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_51.hex_e3.Def_VariableBound_Paper_Rename_Defs
import Definitions.hex_9a.hex_52.Def_VariableBound_Paper_Rename_Code
import Definitions.hex_fc.hex_7f.Def_VariableBound_Paper_Rename_Cert
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_15.hex_f7.Def_ToTuring_Lib_Bool
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Theorems.hex_1e.hex_fa.Thm_PairsToBound_widthN_toN
import Theorems.hex_49.hex_97.Thm_PairsToBound_pow_four_le_lg_iff
import Theorems.hex_11.hex_5a.Thm_ClauseBound_Alg_Decode_stDecM
import Theorems.hex_55.hex_a9.Thm_PairsToBound_three_le_widthOr3


set_option autoImplicit false
section
section
open PairsToBound
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg MainTheoremForms VariableBound.Rename
open Sat3 (CNF)
namespace PairsToBound
theorem _root_.solution (K₀ : ℕ) : TestsTheMainRegime K₀ (inMainRegime K₀) := by
  intro k n φ hk hφ
  obtain ⟨-, hdec⟩ := Decode.stDecM k n φ hk hφ.1
  rw [inMainRegime, hdec, widthN_toN, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    pow_four_le_lg_iff (le_trans (by norm_num) (three_le_widthOr3 φ))]
end PairsToBound
