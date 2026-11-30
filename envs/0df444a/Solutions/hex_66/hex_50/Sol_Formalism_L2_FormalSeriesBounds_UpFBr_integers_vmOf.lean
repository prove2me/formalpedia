-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.integers_vmOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:21.326404+00:00
-- url     : https://prove2.me/submissions/8c0b7701-8904-46f5-9762-1123f430414e

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Theorems.hex_1d.hex_88.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_vmOf_of
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution : (vmOf V).Integers V.RR where
  hom_inj := Subtype.coe_injective
  map_le_one := by
    intro x
    show vmOf V (x : C) ≤ 1
    by_cases hx : (x : C) = 0
    · rw [hx, map_zero]; exact zero_le_one
    obtain ⟨t, ht⟩ := exists_real (V := V) hx
    rw [vmOf_of hx ht]
    have h0 : V.Ge 0 (x : C) := x.2
    unfold VF.Ge at h0
    rw [ht] at h0
    exact NNReal.rpow_le_one (bb_lt V).le (WithTop.coe_le_coe.mp h0)
  exists_of_le_one := by
    intro r hr
    suffices h : V.Ge 0 r from ⟨⟨r, h⟩, rfl⟩
    by_cases hx : r = 0
    · rw [hx]; exact VF.Ge.zero 0
    obtain ⟨t, ht⟩ := exists_real (V := V) hx
    rw [vmOf_of hx ht] at hr
    unfold VF.Ge
    rw [ht]
    refine WithTop.coe_le_coe.mpr ?_
    by_contra hneg
    exact absurd hr (not_le.mpr (NNReal.one_lt_rpow_of_pos_of_lt_one_of_neg (bb_pos V) (bb_lt V) (not_le.mp hneg)))
end Formalism.L2.FormalSeriesBounds.UpFBr
