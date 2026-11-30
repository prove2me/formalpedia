-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.not_isUnit_of_mm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:19.33491+00:00
-- url     : https://prove2.me/submissions/8796c33d-eff4-42ec-86a5-5931bbdea424

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
variable {C : Type} [Field C] (V : VF C)
variable {V}
variable (V)
variable {V}
variable (V)
variable {V}
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution {x : V.RR} (hx : V.MM (x : C)) : ¬ IsUnit x := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h1 : (x : C) * (y : C) = 1 := by
    have := congrArg Subtype.val hy
    simpa using this
  have h2 := congrArg V.v h1
  rw [AddValuation.map_mul, AddValuation.map_one] at h2
  have hy0 : (0 : WithTop ℝ) ≤ V.v (y : C) := y.2
  have hx0 : (0 : WithTop ℝ) < V.v (x : C) := hx
  have h3 : (0 : WithTop ℝ) < V.v (x : C) + V.v (y : C) := lt_of_lt_of_le hx0 (le_add_of_nonneg_right hy0)
  rw [h2] at h3
  exact lt_irrefl _ h3
end Formalism.L2.FormalSeriesBounds.UpFBr
