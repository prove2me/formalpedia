-- Prove2me | solution 1 for Mata2024.lemma3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:38:11.342055+00:00
-- url     : https://prove2.me/submissions/2358972c-339b-4d19-aa32-e7de83142fe4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_03.hex_c3.Thm_Mata2024_Bridges_normalizedUpperResolventRegular
import Theorems.hex_b2.hex_f1.Thm_Mata2024_Bridges_hresCompactReward
import Theorems.hex_d8.hex_dd.Thm_Noba2021_Bridges_compactLocalDensityBound
import Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (hf : M.ν (Ioi 0) < ⊤ ∨ M.ν (Iio 0) < ⊤) :
    ResolventRegular M := by
  intro hV f hf' hLocal q hq b hb
  obtain ⟨C,hC,hCb⟩ := Noba2021.Bridges.compactLocalDensityBound f univ (Icc 0 b)
    isCompact_Icc (subset_univ _) hLocal
  let g := (Icc (0:ℝ) b).indicator f
  have hm : Measurable g := hf'.indicator measurableSet_Icc
  have hB (x : ℝ) : ‖g x‖≤C := by
    by_cases h : x∈Icc 0 b
    · simpa only [g,indicator_of_mem h,Real.norm_eq_abs] using hCb x h
    · simpa only [g,indicator_of_notMem h,norm_zero] using hC
  rw [Mata2024.Bridges.hresCompactReward M q b f]
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have hN : ¬Noba2021.BV N := hV
  rcases hf with h|h
  · exact Mata2024.Bridges.normalizedUpperResolventRegular M hM hV N hN false
      (fun t w => rfl) h q b C hq hb hC g hm hB
  · obtain ⟨L,hX,_,_,hν,hL,_⟩ := Noba2021.Bridges.reflectedNobaModel N
    have hF : L.ν (Ioi 0)<⊤ := by
      rw [hν,Measure.map_apply measurable_neg measurableSet_Ioi]
      have E : (fun z : ℝ => -z) ⁻¹' Ioi 0 = Iio 0 := by ext z; simp
      rwa [E]
    exact Mata2024.Bridges.normalizedUpperResolventRegular M hM hV L (hN ∘ hL.mp) true
      (fun t w => by simpa only [if_true] using hX t w) hF q b C hq hb hC g hm hB
