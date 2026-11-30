-- Prove2me | solution 1 for ThreeSum.LightTernaryTaggedChannel.offset_meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:34:51.28878+00:00
-- url     : https://prove2.me/submissions/c1dce3ba-7f05-4642-ba26-83930bb9b97e

import Definitions.hex_10.hex_ff.Def_Submission_ThreeSum_TernarySignedLayout
import Definitions.hex_d9.hex_d1.Def_Submission_ThreeSum_LightTernaryProductChannel
import Definitions.hex_52.hex_05.Def_Submission_ThreeSum_LightTernaryTaggedChannel
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_2e.hex_aa.Thm_ThreeSum_LightTernaryWeightedHistogram_total_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_a0.hex_d9.Thm_ThreeSum_TernarySignedDigits_carryNat_zero
import Theorems.hex_42.hex_e9.Thm_ThreeSum_TernarySignedReduction_mem_carryCatalog
import Theorems.hex_19.hex_7f.Thm_ThreeSum_TernaryWeightChannels_leftMoment_eval
import Theorems.hex_42.hex_20.Thm_ThreeSum_TernaryWeightChannels_powerCircuit_eval
import Theorems.hex_f3.hex_a6.Thm_ThreeSum_TernaryWeightChannels_rightMoment_eval
import Theorems.hex_b3.hex_98.Thm_ThreeSum_TernaryWeightChannels_scalarPower_eval
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightTernaryWeightedHistogram.total_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernarySignedDigits.carryNat_zero
attribute [local simp] ThreeSum.TernarySignedReduction.mem_carryCatalog
attribute [local simp] ThreeSum.TernaryWeightChannels.leftMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.powerCircuit_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.rightMoment_eval
attribute [local simp] ThreeSum.TernaryWeightChannels.scalarPower_eval
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryTaggedChannel
open Light TernarySignedLayout
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightTernaryTaggedChannel
theorem _root_.solution {p J i : ℕ} (hmain : P[p]? = some offsetBody) (μ : ℕ → ℤ) (hi : i < J + 2)
    (hword : ((J + 3 : ℕ) : ℤ) ≤ lim.word) : Meets lim P p d [i, J] μ 20 (fun r ν => r = (offset J i : ℤ) ∧ ν = μ) :=
  by
  apply Meets.of_body hmain
  unfold offsetBody
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      repeat
        with_unfolding_none
          first
          | refine _root_.Light.Ends.seqAssoc ?_
          | refine _root_.Light.Ends.skipThen ?_)
    refine _root_.Light.Ends.iteIffThen ((i : ℤ) < (J : ℤ)) (fun hlt => ?_) (fun hge => ?_) ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;>
            first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    all_goals
      repeat
        with_unfolding_none
          first
          | refine _root_.Light.Ends.seqAssoc ?_
          | refine _root_.Light.Ends.skipThen ?_
  · have h : i < J := by exact_mod_cast hlt
    have he : (J : ℤ) - 1 - (i : ℤ) = ((J - 1 - i : ℕ) : ℤ) := by omega
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_)
      refine _root_.Light.Ends.setToThen (J - 1 - i : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, he]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [he] <;>
              first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, he] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    exact ⟨by simp [offset, h], rfl⟩
  · have h : ¬i < J := by exact_mod_cast hge
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_)
      refine _root_.Light.Ends.setToThen (i : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [] <;>
              first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    exact ⟨by simp [offset, h], rfl⟩
end ThreeSum.LightTernaryTaggedChannel
