-- Prove2me | solution 1 for Mata2024.Bridges.canonicalLegInjectionUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:06.511582+00:00
-- url     : https://prove2.me/submissions/ca542497-1590-499f-8f2c-bb68bb5d588e

import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_87.hex_89.Thm_Mata2024_Bridges_constantBandCashBenchmark
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y : ℝ≥0→ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a z : ℝ) (s h : ℝ≥0) (hs : s ≤ h)
    (ha : 0 < a ∨ a=0 ∧ LocallyBoundedVariationOn Y univ) (B : ℝ≥0∞) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    let r (z : ℝ) (t : ℝ≥0) := if 0 < a then Rst (G z) a (t:ℝ)
      else (variationOnFromTo Y univ 0 t-Y t)/2+max (-z) 0
    ENNReal.ofReal (r 0 h) ≤ B →
      ENNReal.ofReal (r z s) ≤ B+ENNReal.ofReal (max 0 (-z)) := by
  dsimp only
  let G (v : ℝ) (t : ℝ) := if t < 0 then 0 else v+Y t.toNNReal
  let r (v : ℝ) (t : ℝ≥0) := if 0 < a then Rst (G v) a (t:ℝ)
    else (variationOnFromTo Y univ 0 t-Y t)/2+max (-v) 0
  intro hB
  have H (t : ℝ≥0) : 0 ≤ r 0 t := by
    obtain ⟨L,R,_,hRn,hLR,_,_,_,_⟩ :=
      Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy a 0 ha
    have H := R.mono (show (-1:ℝ) ≤ (t:ℝ) from (by norm_num : (-1:ℝ)≤0).trans t.coe_nonneg)
    rw [hRn (-1) (by norm_num),(hLR t).2] at H
    exact H
  have hMon : r 0 s ≤ r 0 h := by
    obtain ⟨L,R,_,_,hLR,_,_,_,_⟩ :=
      Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy a 0 ha
    have Hs : R (s:ℝ) = r 0 s := (hLR s).2
    have Hh : R (h:ℝ) = r 0 h := (hLR h).2
    exact Hs.symm.trans_le ((R.mono (by exact_mod_cast hs)).trans_eq Hh)
  have he : r z s ≤ r 0 s+max 0 (-z) := by
    by_cases h : 0 < a
    · simpa only [r,if_pos h] using (Mata2024.Bridges.constantBandCashBenchmark Y hy0 hy a z h s).2
    · simp [r,h,max_comm]
  apply (ENNReal.ofReal_le_ofReal (he.trans (add_le_add hMon le_rfl))).trans
  rw [ENNReal.ofReal_add (H _) (le_max_left _ _)]
  exact add_le_add hB le_rfl
