-- Prove2me | solution 1 for Mata2024.Bridges.canonicalResetDeficitBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:15.921093+00:00
-- url     : https://prove2.me/submissions/b0f8b8ac-57f9-4380-8aa8-9985d8ef9e42

import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_3b.hex_74.Thm_Mata2024_Bridges_legSwitchResetDeficit
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0→ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a z m : ℝ) (h : ℝ≥0) (hh : 0 < h)
    (ha : 0 < a ∨ a=0 ∧ LocallyBoundedVariationOn Y univ)
    (C : ℝ≥0∞) (hf : C < ⊤)
    (hC : ∀ s ≤ h, ENNReal.ofReal (|Y s|) ≤ C) :
    let G (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    let l (t : ℝ) := if 0 < a then Lst G a (t.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 t.toNNReal+Y t.toNNReal)/2+max z 0
    let r (t : ℝ) := if 0 < a then Rst G a (t.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 t.toNNReal-Y t.toNNReal)/2+max (-z) 0
    let v := z+Y h+m-leftLim l (h:ℝ)+leftLim r (h:ℝ)
    ENNReal.ofReal (max 0 (-v)) ≤ 2*(C+ENNReal.ofReal (|m|)) := by
  dsimp only
  let G (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
  let l (t : ℝ) := if 0 < a then Lst G a (t.toNNReal:ℝ)
    else (variationOnFromTo Y univ 0 t.toNNReal+Y t.toNNReal)/2+max z 0
  let r (t : ℝ) := if 0 < a then Rst G a (t.toNNReal:ℝ)
    else (variationOnFromTo Y univ 0 t.toNNReal-Y t.toNNReal)/2+max (-z) 0
  obtain ⟨L,R,_,_,hLR,hU,_,_,_⟩ :=
    Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy a z ha
  have hnon : ∀ s < h, 0 ≤ z+Y s-L (s:ℝ)+R (s:ℝ) := by
    intro s _
    have H := (hU (s : ℝ)).1
    simpa only [not_lt.mpr s.coe_nonneg,if_false,Real.toNNReal_coe] using H
  have hAbs (s : ℝ≥0) (hs : s ≤ h) : |Y s| ≤ C.toReal := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hf.ne (hC s hs)
  have hc : ∀ᶠ u in 𝓝[<] (h:ℝ), 0 ≤ u :=
    mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by exact_mod_cast hh))
  have hl : leftLim l (h:ℝ) = leftLim L (h:ℝ) := by
    apply leftLim_eq_of_tendsto
    refine (L.mono.tendsto_leftLim (h:ℝ)).congr' ?_
    filter_upwards [hc] with u hu
    have H := (hLR u.toNNReal).1
    rw [Real.coe_toNNReal _ hu] at H
    exact H
  have hr : leftLim r (h:ℝ) = leftLim R (h:ℝ) := by
    apply leftLim_eq_of_tendsto
    refine (R.mono.tendsto_leftLim (h:ℝ)).congr' ?_
    filter_upwards [hc] with u hu
    have H := (hLR u.toNNReal).2
    rw [Real.coe_toNNReal _ hu] at H
    exact H
  have H := Mata2024.Bridges.legSwitchResetDeficit Y hy h hh L R z m C.toReal
    ENNReal.toReal_nonneg hAbs hnon
  change ENNReal.ofReal (max 0 (-(z+Y h+m-leftLim l (h:ℝ)+leftLim r (h:ℝ)))) ≤ _
  rw [hl,hr]
  have hh : 2*C.toReal+|m| ≤ 2*(C.toReal+|m|) := by nlinarith [abs_nonneg m]
  refine (ENNReal.ofReal_le_ofReal (H.trans hh)).trans_eq ?_
  have hre : 0 ≤ C.toReal+|m| := add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  change ENNReal.ofReal (2*(C.toReal+|m|)) = _
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _),
      ENNReal.ofReal_toReal hf.ne,ENNReal.ofReal_ofNat]
