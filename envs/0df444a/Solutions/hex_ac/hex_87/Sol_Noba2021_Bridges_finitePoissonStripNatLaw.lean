-- Prove2me | solution 1 for Noba2021.Bridges.finitePoissonStripNatLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:39:14.308852+00:00
-- url     : https://prove2.me/submissions/cdb2fd0a-b7b6-4dde-9965-d0dae273c9dc

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_89.hex_67.Thm_Noba2021_Bridges_nNRealPoissonRectangleIntensity
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (N : Ω → Measure (ℝ≥0 × ℝ))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) N)
    (s t : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B) :
    let R := Ioc s t ×ˢ B
    Measurable (fun ω => ⌊(N ω R).toReal⌋₊) ∧
      P.map (fun ω => ⌊(N ω R).toReal⌋₊)=poissonMeasure ((t-s)*(ν B).toNNReal) := by
  dsimp only
  let R := Ioc s t ×ˢ B
  let m := (Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν
  let φ : ℝ≥0∞ → ℕ := fun a => ⌊a.toReal⌋₊
  have hφ : Measurable φ := ENNReal.measurable_toReal.nat_floor
  have hR : MeasurableSet R := measurableSet_Ioc.prod hB
  have hm : Measurable (fun ω => N ω R) := hN.1.1 R hR
  have hEval : m R=(↑(t-s):ℝ≥0∞)*ν B := Noba2021.Bridges.nNRealPoissonRectangleIntensity ν s t B hB
  have hFinite : m R<⊤ := by rw [hEval]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _)
  have hPois := hN.1.2.2.1 R hR hFinite
  refine ⟨hφ.comp hm,?_⟩
  change P.map (φ ∘ (fun ω => N ω R))=_
  rw [← Measure.map_map hφ hm,hPois,Measure.map_map hφ (by fun_prop)]
  have he : φ ∘ (Nat.cast : ℕ → ℝ≥0∞) = id := by
    funext n
    simp [φ]
  rw [he,Measure.map_id,hEval,ENNReal.toNNReal_mul,ENNReal.toNNReal_coe]
