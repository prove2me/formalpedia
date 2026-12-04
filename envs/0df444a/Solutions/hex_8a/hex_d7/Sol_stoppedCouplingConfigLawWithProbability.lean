-- Prove2me | solution 1 for stoppedCouplingConfigLawWithProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:53:10.556033+00:00
-- url     : https://prove2.me/submissions/b042c568-1740-4d37-bc47-21728678cfed

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal)
    (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (Q : Measure (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
      Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hQ : IsProbabilityMeasure Q)
    (hLifeTop : ∀ᵐ w ∂P, life w = ⊤)
    (hRestrict : ∀ᵐ z ∂Q,
      z.2.2.2 = z.1.restrict
        {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1})
    (hMap : Measure.map (fun w => (life w, term w, config w)) P =
      Measure.map (fun z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
        Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) => z.2) Q) :
    Measure.map config P = Measure.map (fun z => z.1) Q := by
  classical
  let f : Ω → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    fun w => (life w, term w, config w)
  let g := fun z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
      Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) => z.2
  have hg : AEMeasurable g Q := measurable_snd.aemeasurable
  have hmapGne : Measure.map g Q ≠ 0 := by
    intro hz
    have hGmass : Measure.map g Q Set.univ = 1 := by
      rw [Measure.map_apply_of_aemeasurable hg MeasurableSet.univ, preimage_univ]
      exact hQ.measure_univ
    rw [hz] at hGmass
    simp at hGmass
  have hf : AEMeasurable f P := by
    apply AEMeasurable.of_map_ne_zero
    rw [hMap]
    exact hmapGne
  have hLifeTopF : ∀ᵐ w ∂P, (f w).1 = ⊤ := by
    simpa [f] using hLifeTop
  have hLifeCoordMeas : MeasurableSet
      {t : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) |
        t.1 = (⊤ : WithTop NNReal)} := by
    measurability
  have hLifeMap : ∀ᵐ t ∂Measure.map f P, t.1 = ⊤ :=
    (ae_map_iff hf hLifeCoordMeas).2 hLifeTopF
  have hLifeMapQ : ∀ᵐ t ∂Measure.map g Q, t.1 = ⊤ := by
    rw [hMap] at hLifeMap
    exact hLifeMap
  have hLifeQ : ∀ᵐ z ∂Q, z.2.1 = ⊤ := by
    simpa [g] using ae_of_ae_map hg hLifeMapQ
  have hRestrictTop : ∀ᵐ z ∂Q, z.2.2.2 = z.1 := by
    filter_upwards [hLifeQ, hRestrict] with z hLife hR
    have hset : {a : NNReal × ExcursionMarkV2 |
        (a.1 : WithTop NNReal) < z.2.1} = Set.univ := by
      ext a
      simpa [hLife] using (WithTop.coe_lt_top a.1)
    rw [hset] at hR
    simpa using hR
  have hConfigLaw : Measure.map config P =
      Measure.map (fun z => z.2.2.2) Q := by
    let f' := hf.mk f
    have hf'meas : Measurable f' := hf.measurable_mk
    have hf'ae : f =ᵐ[P] f' := hf.ae_eq_mk
    have hcomp : (fun w => config w) =ᵐ[P] (fun w => (f' w).2.2) := by
      filter_upwards [hf'ae] with w hw
      simpa [f] using congrArg (fun t => t.2.2) hw
    calc
      Measure.map config P = Measure.map (fun w => (f' w).2.2) P :=
        Measure.map_congr hcomp
      _ = Measure.map (fun t => t.2.2) (Measure.map f' P) := by
        symm
        exact Measure.map_map (measurable_snd.comp measurable_snd) hf'meas
      _ = Measure.map (fun t => t.2.2) (Measure.map f P) := by
        rw [← Measure.map_congr hf'ae]
      _ = Measure.map (fun t => t.2.2) (Measure.map g Q) := by rw [hMap]
      _ = Measure.map (fun z => z.2.2.2) Q := by
        simpa [g, Function.comp_def] using
          (Measure.map_map (g := fun t => t.2.2) (f := g)
            (measurable_snd.comp measurable_snd) measurable_snd)
  calc
    Measure.map config P = Measure.map (fun z => z.2.2.2) Q := hConfigLaw
    _ = Measure.map (fun z => z.1) Q := Measure.map_congr hRestrictTop

