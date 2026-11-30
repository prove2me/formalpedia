-- Prove2me | solution 1 for SparsificationLemma.stCountOfExactlyOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T06:58:41.262685+00:00
-- url     : https://prove2.me/submissions/7b3462ec-d6aa-4858-b13b-c9dfd1a8d0b1

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_93.hex_bd.Def_SparsificationLemma_Defs
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Definitions.hex_26.hex_bf.Def_CountKSatRate_Leaf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Tauto
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Theorems.hex_ff.hex_e6.Thm_SparsificationLemma_exactlyOne_iff_countP
import Theorems.hex_d1.hex_ce.Thm_SparsificationLemma_cntN_eq_sum
import Theorems.hex_4b.hex_8f.Thm_SparsificationLemma_sum_cntN
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open SparsificationLemma
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate
open CountKSat.StepCount
namespace SparsificationLemma
theorem _root_.solution : StCountOfExactlyOne := by
  intro n ψ Φ h
  rw [sum_cntN, cntN_eq_sum]
  exact Finset.sum_congr rfl fun a _ => ((exactlyOne_iff_countP (ext a) ψ Φ).1 (h (ext a))).symm
end SparsificationLemma
