-- Prove2me | solution 1 for VariableBound.paramIneq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T18:59:59.278699+00:00
-- url     : https://prove2.me/submissions/8367625c-334f-454a-98cb-df57915f0029

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_eb.hex_90.Def_VariableBound_Params_Defs
import Definitions.hex_e9.hex_31.Def_ClauseBound_ParityChecks_Binom
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Theorems.hex_3b.hex_0c.Thm_VariableBound_Ineq_m_div_lt
import Theorems.hex_65.hex_ba.Thm_VariableBound_Ineq_three_m_lt
import Theorems.hex_c0.hex_b5.Thm_VariableBound_Ineq_six_le
import Theorems.hex_7f.hex_6e.Thm_P2M_VariableBound_Ineq_beta_le__a4c5e212e2ce
import Theorems.hex_78.hex_97.Thm_P2M_VariableBound_Ineq_beta_le__a4eb7ef2dfed
import Theorems.hex_64.hex_b6.Thm_VariableBound_Ineq_rb_le
import Theorems.hex_a2.hex_c8.Thm_VariableBound_Ineq_large
import Theorems.hex_a9.hex_c2.Thm_VariableBound_Ineq_p_rb
import Theorems.hex_d0.hex_38.Thm_VariableBound_Ineq_tb_le

set_option autoImplicit false
section
section
open VariableBound
open AppVariables
namespace VariableBound
theorem _root_.solution : ParamIneq where
  sb_lt n Δ m nb hΔ hm h := by
    have h1 := Ineq.m_div_lt hΔ hm h
    refine ⟨h1, ?_⟩
    rw [mul_div_assoc]
    linarith
  three_m n Δ m nb hΔ hm h := ⟨Ineq.three_m_lt hΔ hm h, Ineq.six_le hΔ⟩
  beta_le n Δ m nb hΔ hnm hm h := ⟨Ineq.beta_le₁ hΔ hnm hm h, Ineq.beta_le₂ (by omega) h⟩
  rb_le β rb h := Ineq.rb_le h
  large n Δ m nb rb hΔ hnm hm h hr hn := Ineq.large hΔ hnm hm h hr hn
  p_rb n Δ nb rb hΔ h hr := Ineq.p_rb hΔ h hr
  tb_le n Δ m nb rb tb hΔ hm h hr ht := Ineq.tb_le hΔ hm h hr ht
end VariableBound
