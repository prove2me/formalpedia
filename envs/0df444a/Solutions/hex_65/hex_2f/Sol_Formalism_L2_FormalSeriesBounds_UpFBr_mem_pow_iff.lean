-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.mem_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:36.029577+00:00
-- url     : https://prove2.me/submissions/b5c4e9fc-7239-40ff-985f-4996b3304a9d

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Theorems.hex_25.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_v_l_pow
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
theorem _root_.solution (n : ℕ) (x : V.RR) :
    x ∈ (Ideal.span {((V.l : ℕ) : V.RR)} ^ n • ⊤ : Submodule V.RR V.RR) ↔ V.Ge n (x : C) := by
  have hl : (V.l : C) ≠ 0 := by
    intro h
    have h1 := V.v_l
    rw [h, AddValuation.map_zero] at h1
    simp at h1
  have hln : (V.l : C) ^ n ≠ 0 := pow_ne_zero _ hl
  rw [Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    show ((n : ℝ) : WithTop ℝ) ≤ V.v ((((((V.l : ℕ) : V.RR) ^ n * y : V.RR)) : C))
    push_cast
    rw [AddValuation.map_mul, v_l_pow]
    have hy : (0 : WithTop ℝ) ≤ V.v (y : C) := y.2
    exact le_add_of_nonneg_right hy
  · intro hx
    have hxy : (x : C) = (V.l : C) ^ n * ((x : C) / (V.l : C) ^ n) := by
      field_simp
    have h2 : V.v (x : C) = ((n : ℝ) : WithTop ℝ) + V.v ((x : C) / (V.l : C) ^ n) := by
      conv_lhs => rw [hxy]
      rw [AddValuation.map_mul, v_l_pow]
    have h3 : ((n : ℝ) : WithTop ℝ) + 0 ≤ ((n : ℝ) : WithTop ℝ) + V.v ((x : C) / (V.l : C) ^ n) := by
      rw [add_zero, ← h2]
      exact hx
    have hy : V.Ge 0 ((x : C) / (V.l : C) ^ n) := (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp h3
    refine ⟨⟨(x : C) / (V.l : C) ^ n, hy⟩, ?_⟩
    apply Subtype.ext
    show (x : C) = ((((V.l : ℕ) : V.RR) ^ n : V.RR) : C) * ((x : C) / (V.l : C) ^ n)
    push_cast
    exact hxy
end Formalism.L2.FormalSeriesBounds.UpFBr
