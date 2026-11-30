-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalBivariatePoissonMarginalsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:33:43.017602+00:00
-- url     : https://prove2.me/submissions/0eb79f5f-a077-4e39-811c-f8884cac5b48

import Theorems.hex_e9.hex_f4.Thm_Kyprianou_Ch05_canonicalBivariatePoissonProjectionLinearV1
import Theorems.hex_ab.hex_0c.Thm_Kyprianou_Ch05_bivariateProjectionCharacteristicV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch05_bivariateLawEqOfProjectionCharV1
import Theorems.hex_46.hex_81.Thm_Kyprianou_Ch05_canonicalPositivePoissonCharFunV1WeightedV1
import Theorems.hex_02.hex_59.Thm_Kyprianou_Ch05_positivePoissonStripMeasurableAmbientV1WeightedV1
import Mathlib.MeasureTheory.Measure.AEMeasurable
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η d e : ℝ) (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (h : IsKilledBivariateSubordinator P X Y death η d e Pi)
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ t : NNReal, P.map (fun w => (X t w,Y t w)) =
      Q.map (fun w => (C Prod.fst d t w,C Prod.snd e t w)) := by
  dsimp only
  intro t
  let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (w : Λ) =>
    c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  let U : Ω → ℝ × ℝ := fun w => (X t w,Y t w)
  let V : Λ → ℝ × ℝ := fun w => (C Prod.fst d w,C Prod.snd e w)
  have hU : AEMeasurable U P := (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X h.1.1 t).prodMk
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y h.2.1.1 t)
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,_,hs,hi,_⟩ := hh
  have hm (q : ℝ × ℝ → ℝ) (hq : Measurable q)
      (hqint : Integrable (fun z => min (1 : ℝ) |q z|) Pi) (c : ℝ) :
      Measurable (C q c) :=
    (positivePoissonStripMeasurableAmbientV1WeightedV1 q hq Q Pi K Z hd hqint 0 t).const_add _
  have hi1 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.1|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 1 0 zero_le_one le_rfl
  have hi2 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.2|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 0 1 le_rfl zero_le_one
  have hV : Measurable V := (hm _ measurable_fst hi1 d).prodMk (hm _ measurable_snd hi2 e)
  letI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU
  letI : IsProbabilityMeasure (Q.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  change P.map U = Q.map V
  apply bivariateLawEqOfProjectionCharV1
  · rw [ae_map_iff hU]
    · filter_upwards [h.1.2,h.2.1.2] with w hw hv
      constructor
      · simpa [U,congrFun h.1.1.start_zero w] using hw (show (0 : NNReal) ≤ t from zero_le)
      · simpa [U,congrFun h.2.1.1.start_zero w] using hv (show (0 : NNReal) ≤ t from zero_le)
    · exact (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
  · intro a b ha hb u
    let q : ℝ × ℝ → ℝ := fun z => a*z.1+b*z.2
    have hq : Measurable q := by fun_prop
    have hqi := bivariateTruncatedProjectionIntegrableV1 Pi hs hi a b ha.le hb.le
    rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hU,
      Measure.map_map hq hV]
    have he : (q ∘ V) =ᵐ[Q] C q (a*d+b*e) := by
      filter_upwards [canonicalBivariatePoissonProjectionLinearV1 Q Pi K Z hd hs hi d e a b ha.le hb.le] with w hw
      exact (hw t).symm
    rw [Measure.map_congr he]
    have hp := bivariateProjectionCharacteristicV1 P X Y death η d e Pi h a b ha.le hb.le t u
    have hc := canonicalPositivePoissonCharFunV1WeightedV1 q hq Q Pi K Z hd hqi (a*d+b*e) t u
    have hdrift : d*a+e*b = a*d+b*e := by ring
    dsimp only at hp
    rw [hdrift] at hp
    exact hp.trans hc.symm
