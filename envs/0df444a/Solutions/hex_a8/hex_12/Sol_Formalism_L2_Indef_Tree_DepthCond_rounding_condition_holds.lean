-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthCond.rounding_condition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:40:57.807136+00:00
-- url     : https://prove2.me/submissions/d70c75c2-96d3-43c1-88fc-b50fa70c45ba

import Mathlib
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.DIV Formalism.BasicNotions
namespace Formalism.L2.Indef.Tree.DepthCond
theorem _root_.solution : RoundCore := by
  intro e₁ e₂ x E h1 h2 hE
  have he1 : (0 : ℝ) < e₁ := by exact_mod_cast h1
  have he2 : (0 : ℝ) < e₂ := by exact_mod_cast h2
  have hc : (⌈(e₂ : ℝ) * x⌉ : ℝ) < (e₂ : ℝ) * x + 1 := Int.ceil_lt_add_one _
  have hE' : (E : ℝ) ≤ (e₁ : ℝ) * (⌈(e₂ : ℝ) * x⌉ : ℝ) := by exact_mod_cast hE
  have hlt : (E : ℝ) < (e₁ : ℝ) * ((e₂ : ℝ) * x + 1) :=
    lt_of_le_of_lt hE' (mul_lt_mul_of_pos_left hc he1)
  rw [div_lt_iff₀ (mul_pos he1 he2)]
  have heq : (x + 1 / (e₂ : ℝ)) * ((e₁ : ℝ) * (e₂ : ℝ)) = (e₁ : ℝ) * ((e₂ : ℝ) * x + 1) := by
    field_simp
  rw [heq]
  exact hlt
end Formalism.L2.Indef.Tree.DepthCond
