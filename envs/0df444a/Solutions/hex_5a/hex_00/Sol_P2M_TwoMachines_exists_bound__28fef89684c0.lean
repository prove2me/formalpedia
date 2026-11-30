-- Prove2me | solution 1 for P2M_TwoMachines_exists_bound__28fef89684c0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T20:50:58.554071+00:00
-- url     : https://prove2.me/submissions/d768b1c5-5c32-4484-90e0-2b78a6e4b657

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f4.hex_f8.Def_TwoMachines_Defs
import Definitions.hex_13.hex_89.Def_Wrap_CodingExists
import Definitions.hex_4d.hex_a1.Def_CircuitLowerBound_Tab_Sound
import Definitions.hex_a9.hex_69.Def_CountKSat_Host
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_14.hex_15.Def_ToTuring_Closure_Cases
import Definitions.hex_2b.hex_3b.Def_ToTuring_Lib_List1b
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Theorems.hex_bf.hex_45.Thm_Groundwork_PB_add
import Theorems.hex_31.hex_55.Thm_Groundwork_PB_comp
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_eb.hex_9b.Thm_Groundwork_PB_mono_bound
import Theorems.hex_27.hex_57.Thm_Groundwork_PB_mul
import Theorems.hex_09.hex_81.Thm_Groundwork_PB_pow
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_65.hex_c4.Thm_Groundwork_Unary_add
import Theorems.hex_62.hex_b5.Thm_Groundwork_Unary_comp
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_72.hex_aa.Thm_Groundwork_Unary_mul
import Theorems.hex_56.hex_9f.Thm_P2M_Groundwork_PB_id__8af0b594aff4
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f



set_option autoImplicit false
section
section
open TwoMachines
open Turing Groundwork Wrap CircuitLowerBound.Tab
variable {M₁ M₂ : TM2ComputableAux Bool Bool}
namespace TwoMachines
theorem _root_.solution (q₀ a₁ a₂ c₁ c₂ : ℕ) : ∃ q : ℕ, ∀ t n p₁ p₂ : ℕ, p₁ ≤ c₁ * (3 * n + 2 + 1) ^ c₁ → p₂ ≤ c₂ * (3 * n + 2 + 1) ^ c₂ →
    q₀ * (t + 1) * (n + (a₁ * (p₁ + 1) + a₁ * t + (a₂ * (p₂ + 1) + a₂ * t)) + 1) ^ q₀ ≤ q * (t + n + 1) ^ q := by
  have pP : ∀ c : ℕ, PB fun m => c * (3 * m + 2 + 1) ^ c := fun c => (PB.mono_bound c).1.comp (((PB.const 3).mul PB.id').add (PB.const 2))
  have pG : PB fun m => q₀ * (m + 1) * (m + (a₁ * (c₁ * (3 * m + 2 + 1) ^ c₁ + 1) + a₁ * m + (a₂ * (c₂ * (3 * m + 2 + 1) ^ c₂ + 1) + a₂ * m)) + 1) ^ q₀ :=
    ((PB.const q₀).mul (PB.id'.add (PB.const 1))).mul
      (((PB.id'.add ((((PB.const a₁).mul ((pP c₁).add (PB.const 1))).add ((PB.const a₁).mul PB.id')).add
        (((PB.const a₂).mul ((pP c₂).add (PB.const 1))).add ((PB.const a₂).mul PB.id')))).add (PB.const 1)).pow q₀)
  obtain ⟨q, hq⟩ := pG
  refine ⟨q, fun t n p₁ p₂ hp₁ hp₂ => le_trans ?_ (hq (t + n))⟩
  have m₁ : c₁ * (3 * n + 2 + 1) ^ c₁ ≤ c₁ * (3 * (t + n) + 2 + 1) ^ c₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) c₁)
  have m₂ : c₂ * (3 * n + 2 + 1) ^ c₂ ≤ c₂ * (3 * (t + n) + 2 + 1) ^ c₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) c₂)
  have u₁ : a₁ * (p₁ + 1) ≤ a₁ * (c₁ * (3 * (t + n) + 2 + 1) ^ c₁ + 1) := Nat.mul_le_mul_left _ (by omega)
  have u₂ : a₂ * (p₂ + 1) ≤ a₂ * (c₂ * (3 * (t + n) + 2 + 1) ^ c₂ + 1) := Nat.mul_le_mul_left _ (by omega)
  have v₁ : a₁ * t ≤ a₁ * (t + n) := Nat.mul_le_mul_left _ (by omega)
  have v₂ : a₂ * t ≤ a₂ * (t + n) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) q₀)
end TwoMachines
