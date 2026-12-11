-- Prove2me | solution 1 for Mata2024.Bridges.canonicalLegStieltjesPair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:47:28.079668+00:00
-- url     : https://prove2.me/submissions/b23eada1-2375-4bce-9cb3-dae92e59fae1

import Theorems.hex_8f.hex_02.Thm_Mata2024_Bridges_positiveLegReflectionPath
import Theorems.hex_b2.hex_a6.Thm_Mata2024_Bridges_variableUpperPolicyPathBundle
import Theorems.hex_48.hex_5a.Thm_Noba2021_Bridges_zeroBarrierVariationPair
import Theorems.hex_bd.hex_71.Thm_Noba2021_Bridges_zeroBarrierPathJordan
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y) (b x : ℝ)
    (hb : 0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) :
    let y (t : ℝ) := if t < 0 then 0 else x+Y t.toNNReal
    let Q := variationOnFromTo Y univ 0
    let l (t : ℝ≥0) := if 0 < b then Lst y b (t : ℝ) else (Q t+Y t)/2+max x 0
    let r (t : ℝ≥0) := if 0 < b then Rst y b (t : ℝ) else (Q t-Y t)/2+max (-x) 0
    ∃ U V : StieltjesFunction ℝ, (∀ t < 0, U t = 0) ∧ (∀ t < 0, V t = 0) ∧
      (∀ t : ℝ≥0, U (t : ℝ) = l t ∧ V (t : ℝ) = r t) ∧
      (∀ t : ℝ, y t-U t+V t ∈ Icc 0 b) ∧
      U.measure {t | y t-U t+V t < b} = 0 ∧ V.measure {t | 0 < y t-U t+V t} = 0 ∧
      U.measure ⟂ₘ V.measure := by
  dsimp only
  rcases hb with hb | ⟨rfl,hBV⟩
  · have H := Mata2024.Bridges.positiveLegReflectionPath Y hy b x hb
    let y (t : ℝ) := if t < 0 then 0 else x+Y t.toNNReal
    let A (t : ℝ≥0) := Lst y b (t : ℝ)
    let B (t : ℝ≥0) := Rst y b (t : ℝ)
    obtain ⟨hAm,hBm,hA0,hB0,hAr,hBr,hBand,hμ,hν,hSing⟩ := H
    obtain ⟨U,V,hUn,hVn,hUV,hBand',hMu,hNu,hs⟩ :=
      Mata2024.Bridges.variableUpperPolicyPathBundle (fun t => x+Y t) A B (fun _ => b)
        (fun _ => hb.le) hAm hBm hA0 hB0 hAr hBr hBand hμ hν hSing
    exact ⟨U,V,hUn,hVn,fun t => by simpa only [if_pos hb] using hUV t,hBand',hMu,hNu,hs⟩
  · let Q := variationOnFromTo Y univ 0
    let A (t : ℝ≥0) := (Q t+Y t)/2+max x 0
    let B (t : ℝ≥0) := (Q t-Y t)/2+max (-x) 0
    obtain ⟨hl,hr,hl0,hr0,hlc,hrc,hbal,_⟩ :=
      Noba2021.Bridges.zeroBarrierVariationPair Y x hy0 hBV (fun t => (hy t).1)
    have hBand (t : ℝ≥0) : x+Y t-A t+B t ∈ Icc 0 0 := by
      have hh := hbal t
      change A t-B t = x+Y t at hh
      have H : x+Y t-A t+B t = 0 := by linarith
      simp [H]
    have hSig : pathMeasure A ⟂ₘ pathMeasure B :=
      Noba2021.Bridges.zeroBarrierPathJordan Y x hy0 hBV (fun t => (hy t).1)
    have hn (D : ℝ≥0 → ℝ) (hm : Monotone D) (h0 : 0 ≤ D 0)
        (hrc : ∀ t, ContinuousWithinAt D (Ici t) t) : pathMeasure D (Iio 0) = 0 := by
      obtain ⟨F,hFn,_,hf⟩ := Noba2021.Bridges.policyRegulatorStieltjes D hm h0 hrc
      rw [← hf]
      exact (Noba2021.Bridges.atomStieltjesBridge F hFn).2
    have he : {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-A t.toNNReal+B t.toNNReal = 0}ᶜ = Iio 0 := by
      ext t
      have h := Set.mem_Icc.mp (hBand t.toNNReal)
      have hh := le_antisymm h.2 h.1
      simp only [mem_compl_iff,mem_setOf_eq,hh,and_true,not_le,mem_Iio]
    have hA : pathMeasure A
        {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-A t.toNNReal+B t.toNNReal = 0}ᶜ = 0 := by
      rw [he]; exact hn _ hl hl0 hlc
    have hB : pathMeasure B
        {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-A t.toNNReal+B t.toNNReal = 0}ᶜ = 0 := by
      rw [he]; exact hn _ hr hr0 hrc
    obtain ⟨U,V,hUn,hVn,hUV,hBand',hMu,hNu,hs⟩ :=
      Mata2024.Bridges.variableUpperPolicyPathBundle (fun t => x+Y t) A B (fun _ => 0)
        (fun _ => le_rfl) hl hr hl0 hr0 hlc hrc hBand hA hB hSig
    exact ⟨U,V,hUn,hVn,fun t => by simpa only [lt_irrefl,if_false] using hUV t,hBand',hMu,hNu,hs⟩
