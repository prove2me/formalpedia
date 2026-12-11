-- Prove2me | solution 1 for Mata2024.Bridges.canonicalLegLeftOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:44:53.594472+00:00
-- url     : https://prove2.me/submissions/571d0d05-da2c-4f1e-a174-bd6fe6038ad5

import Theorems.hex_1f.hex_a8.Thm_Mata2024_Bridges_canonicalLegAllOrder
import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (b x y : ℝ) (hb : 0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) (hxy : x ≤ y) :
    let G (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+Y s.toNNReal
    let l (z s : ℝ) := if 0 < b then Lst (G z) b (s.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 s.toNNReal+Y s.toNNReal)/2+max z 0
    let r (z s : ℝ) := if 0 < b then Rst (G z) b (s.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 s.toNNReal-Y s.toNNReal)/2+max (-z) 0
    ∀ d > 0, leftLim (l x) d ≤ leftLim (l y) d ∧ leftLim (r y) d ≤ leftLim (r x) d ∧
      x-leftLim (l x) d+leftLim (r x) d ≤ y-leftLim (l y) d+leftLim (r y) d := by
  dsimp only
  let G (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+Y s.toNNReal
  let l (z s : ℝ) := if 0 < b then Lst (G z) b (s.toNNReal:ℝ)
    else (variationOnFromTo Y univ 0 s.toNNReal+Y s.toNNReal)/2+max z 0
  let r (z s : ℝ) := if 0 < b then Rst (G z) b (s.toNNReal:ℝ)
    else (variationOnFromTo Y univ 0 s.toNNReal-Y s.toNNReal)/2+max (-z) 0
  intro d hd
  change leftLim (l x) d ≤ leftLim (l y) d ∧ leftLim (r y) d ≤ leftLim (r x) d ∧ _
  have hb' : 0 ≤ b := hb.elim (fun h => h.le) (fun h => h.1.symm.le)
  have hc : ∀ᶠ u in 𝓝[<] d, 0 ≤ u := mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hd)
  have tend (z : ℝ) :
      Tendsto (l z) (𝓝[<] d) (𝓝 (leftLim (l z) d)) ∧
      Tendsto (r z) (𝓝[<] d) (𝓝 (leftLim (r z) d)) := by
    obtain ⟨L,R,_,_,hLR,_,_,_,_⟩ :=
      Mata2024.Bridges.canonicalLegStieltjesPair Y hy0 hy b z hb
    have H (s : ℝ) (hs : 0 ≤ s) : L s = l z s ∧ R s = r z s := by
      have E := hLR s.toNNReal
      rwa [Real.coe_toNNReal _ hs] at E
    have hl := (L.mono.tendsto_leftLim d).congr' (hc.mono (fun s hs => (H s hs).1))
    have hr := (R.mono.tendsto_leftLim d).congr' (hc.mono (fun s hs => (H s hs).2))
    exact ⟨(leftLim_eq_of_tendsto hl).symm ▸ hl,(leftLim_eq_of_tendsto hr).symm ▸ hr⟩
  have H (s : ℝ) : l x s ≤ l y s ∧ r y s ≤ r x s ∧ x-l x s+r x s ≤ y-l y s+r y s := by
    have H := Mata2024.Bridges.canonicalLegAllOrder Y hy0 hy b x y hb' hxy s.toNNReal
    exact ⟨H.1,H.2.1,by
      have H := H.2.2
      change x+Y s.toNNReal-l x s+r x s ≤ y+Y s.toNNReal-l y s+r y s at H
      linarith⟩
  have hx := tend x
  have hy' := tend y
  refine ⟨le_of_tendsto_of_tendsto hx.1 hy'.1 (Eventually.of_forall (fun s => (H s).1)),
    le_of_tendsto_of_tendsto hy'.2 hx.2 (Eventually.of_forall (fun s => (H s).2.1)),?_⟩
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hx.1).add hx.2)
    ((tendsto_const_nhds.sub hy'.1).add hy'.2) (Eventually.of_forall (fun s => (H s).2.2))
