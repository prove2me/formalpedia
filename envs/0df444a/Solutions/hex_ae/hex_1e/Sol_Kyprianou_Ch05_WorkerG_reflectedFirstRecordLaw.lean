-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.reflectedFirstRecordLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:51:18.260877+00:00
-- url     : https://prove2.me/submissions/cff4ccde-4e33-4720-9777-890dbb8b0a98

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_e1.hex_ad.Thm_Kyprianou_Ch04_cor412_deficit_law_equal
import Theorems.hex_bc.hex_5f.Thm_Kyprianou_Ch04_cor412_passage_position_meas
import Theorems.hex_a9.hex_0f.Thm_Kyprianou_Ch05_WorkerG_integratedTailDefectiveDensity

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : Filtration NNReal mΩ} (L : SpectrallyNegativeLevy P G)
    (hBV : L.BoundedVariation) (hd : 0 < L.drift)
    (hmean : 0 < derivWithin L.ψ (Ici 0) 0)
    (nu : Measure ℝ) (m : ℝ) (hm : 0 < m)
    (hnu : L.ν = nu.map (fun z => -z))
    (hfin : ∀ z > 0, nu (Ioi z) ≠ ⊤)
    (f : Ω → NNReal)
    (hf : ∀ w, Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w ≠ ⊤ →
      Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w = (f w : WithTop NNReal)) :
    (P.restrict {w | Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w ≠ ⊤}).map
      (fun w => -L.X (f w) w) =
      ENNReal.ofReal (m/L.drift) • ascendingRecordJumpDistribution nu m := by
  let D := {w | Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w ≠ ⊤}
  let k := (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun y => ENNReal.ofReal (1/L.drift) * L.ν (Iio (-y)))
  have he : (P.restrict D).map (fun w => L.X (f w) w) = k.map (fun y => -y) :=
    Kyprianou.Ch04.cor412_deficit_law_equal L hBV hd hmean f hf
  have hme : AEMeasurable (fun w => L.X (f w) w) (P.restrict D) :=
    Kyprianou.Ch04.cor412_passage_position_meas L f hf
  have hn : Measurable (fun z : ℝ => -z) := by fun_prop
  have hmap := congrArg (fun M : Measure ℝ => M.map (fun y => -y)) he
  rw [AEMeasurable.map_map_of_aemeasurable hn.aemeasurable hme,
    Measure.map_map hn hn] at hmap
  have hk : k = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y => ENNReal.ofReal (1/L.drift) * nu (Ioi y)) := by
    dsimp [k]
    congr 1
    funext y
    rw [hnu, Measure.map_apply hn measurableSet_Iio]
    have hpre : (fun z : ℝ => -z) ⁻¹' Iio (-y) = Ioi y := by
      ext z
      simp
    rw [hpre]
  have hid : (fun z : ℝ => -z) ∘ (fun z : ℝ => -z) = id := by
    funext z
    simp
  rw [hid, Measure.map_id, hk, Kyprianou.Ch05.WorkerG.integratedTailDefectiveDensity nu m L.drift hm hd hfin] at hmap
  exact hmap
