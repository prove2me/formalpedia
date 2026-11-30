-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.finiteZeroMeanLevyOscillates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:38:54.088226+00:00
-- url     : https://prove2.me/submissions/12b67a4a-60c9-4201-9a16-724caf14f580

import Theorems.hex_8d.hex_24.Thm_Kyprianou_Ch07_Bridges_finiteMeanPartsIntegrableAndMean
import Theorems.hex_24.hex_12.Thm_Kyprianou_Ch07_Bridges_levyMeshIncrementAndShiftLaws
import Theorems.hex_9d.hex_5b.Thm_Kyprianou_Ch07_Bridges_zeroMeanStationaryWalkCannotDriftDown
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_17.hex_59.Thm_Kyprianou_Ch07_negativeDriftReflectedIffPositiveDrift
import Theorems.hex_b1.hex_9f.Thm_Kyprianou_Ch07_driftingOscillatingIntegralTrichotomy
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hEqual : Kyprianou.Ch07.positiveMeanPart P X = Kyprianou.Ch07.negativeMeanPart P X)
    (hFin : Kyprianou.Ch07.positiveMeanPart P X < ⊤)
    (hNontrivial : Kyprianou.Ch07.IsNontrivialLevyProcess P X) :
    Kyprianou.Ch07.OscillatesAtInfinity P X := by
  obtain ⟨hiAbs,he⟩ := Kyprianou.Ch07.Bridges.finiteMeanPartsIntegrableAndMean
    P X (hX.1 1) hFin (hEqual ▸ hFin)
  have hiX : Integrable (X 1) P := by
    apply hiAbs.mono' (hX.1 1).aestronglyMeasurable
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]
  have hzX : (∫ w, X 1 w ∂P)=0 := by rw [he,hEqual,sub_self]
  have hNoDown (Y : NNReal → Omega → Real) (hY : Kyprianou.Ch06.IsRealLevyProcess P Y)
      (hiY : Integrable (Y 1) P) (hzY : (∫ w, Y 1 w ∂P)=0) :
      ¬ Kyprianou.Ch07.DriftsToNegInfinity P Y := by
    intro hD
    let S (n : Nat) := Y (n:NNReal)
    have hm (n : Nat) : Measurable (S n) := hY.1 _
    obtain ⟨_,hId,hShift⟩ := Kyprianou.Ch07.Bridges.levyMeshIncrementAndShiftLaws P Y hY 1
    simp only [mul_one] at hId hShift
    have hLaw (n : Nat) : IdentDistrib (fun w => S (n+1) w-S n w) (Y 1) P P :=
      ⟨((hm (n+1)).sub (hm n)).aemeasurable,(hY.1 1).aemeasurable,hId n⟩
    have hi (n : Nat) : Integrable (fun w => S (n+1) w-S n w) P :=
      (hLaw n).integrable_iff.mpr hiY
    have hz (n : Nat) : (∫ w, S (n+1) w-S n w ∂P)=0 :=
      (hLaw n).integral_eq.trans hzY
    apply Kyprianou.Ch07.Bridges.zeroMeanStationaryWalkCannotDriftDown P S hm hShift hi hz
    filter_upwards [hD] with w hw
    exact hw.comp (tendsto_natCast_atTop_atTop (R:=NNReal))
  have hN := hNoDown X hX hiX hzX
  let Y (t : NNReal) (w : Omega) := -X t w
  have hY := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hP : ¬ Kyprianou.Ch07.DriftsToPosInfinity P X := by
    intro hp
    apply hNoDown Y hY hiX.neg
    · change (∫ w, -X 1 w ∂P)=0
      rw [integral_neg,hzX,neg_zero]
    · exact (Kyprianou.Ch07.negativeDriftReflectedIffPositiveDrift P X).2 hp
  have ht := Kyprianou.Ch07.driftingOscillatingIntegralTrichotomy P X hX
  have hp : Kyprianou.Ch07.nonnegativeSignIntegral P X=⊤ := by
    by_contra h
    exact hN (ht.1 (lt_top_iff_ne_top.mpr h))
  have hn : Kyprianou.Ch07.nonpositiveSignIntegral P X=⊤ := by
    by_contra h
    exact hP (ht.2.1 (lt_top_iff_ne_top.mpr h))
  exact ht.2.2 hp hn hNontrivial
