-- Prove2me | solution 1 for RefractedLevy2010.Bridges.strictLowerLanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:26.056686+00:00
-- url     : https://prove2.me/submissions/b3522a38-351c-49be-bfb6-6031e59e3894

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hL : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (t : ℝ≥0) (ht : 0 < t) (hStop : (t : ℝ≥0∞) ≤ lower U 0 ω) (hNeg : U t ω < 0) :
    lower U 0 ω = (t : ℝ≥0∞) ∧ 0 ≤ leftValue U t ω ∧ U t ω-leftValue U t ω < 0 := by
  have hEq : lower U 0 ω = (t : ℝ≥0∞) :=
    le_antisymm ((iInf_le _ t).trans (iInf_le _ ⟨ht,hNeg⟩)) hStop
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨l,hl⟩ := hL t ht
  have hh : leftValue U t ω = l := by rw [leftValue,if_neg ht.ne',hl.liminf_eq]
  have hI : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (0 : ℝ≥0) t := Ioo_mem_nhdsLT ht
  have hU : ∀ᶠ s in 𝓝[<] t, 0 ≤ U s ω := hI.mono fun s hs => by
    by_contra! h
    have Hu : lower U 0 ω ≤ (s : ℝ≥0∞) := (iInf_le _ s).trans (iInf_le _ ⟨hs.1,h⟩)
    exact (ENNReal.coe_lt_coe.mpr hs.2).not_ge (hStop.trans Hu)
  have h0 : 0 ≤ l := ge_of_tendsto hl hU
  exact ⟨hEq,hh.symm ▸ h0,sub_lt_zero.mpr (hNeg.trans_le (hh.symm ▸ h0))⟩
