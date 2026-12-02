-- Prove2me | solution 1 for Besicovitch.sStar_mem_closedOpen_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:25.755158+00:00
-- url     : https://prove2.me/submissions/e2c57d6b-81c8-4118-90f0-7a4287b3572d

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_20.hex_00.Thm_Besicovitch_c_lower_le_cStar
public import Theorems.hex_93.hex_f0.Thm_Besicovitch_cStar_lt_c_upper

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution (h : ∃ c B : ℝ, IsEndpointPair c B) :
    6933064218259048 / 10 ^ 16 ≤ sStar ∧
      sStar < 6933064218259050 / 10 ^ 16 := by
  constructor
  · rw [sStar]
    have hc := c_lower_le_cStar h
    norm_num at hc ⊢
    linarith
  · rw [sStar]
    have hc := cStar_lt_c_upper h
    norm_num at hc ⊢
    linarith
end Besicovitch
