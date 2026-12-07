-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_population_first_band_exit_and_clipped_path_weight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:22:18.383202+00:00
-- url     : https://prove2.me/submissions/8abc7fc2-69a1-4c56-af5f-f5a76b7cd9c3

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_b4.hex_7d.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_adapted_first_open_entrance_bounded_stop
import Theorems.hex_8d.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_finite_band_population_supplies_clipped_positive_weight
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (F : Filtration Time m)
    (hF : ∀ t, F t = naturalPast Y t)
    (x d D T : Time) (hd : 0 < d) (hdD : d ≤ D) :
    ∃ (b : Ω → Mass) (wgt : Ω → ℝ → ℝ≥0),
      IsStoppingTime F.rightCont b ∧ (∀ w, b w ≤ (T : Mass)) ∧
      (∀ w, Measurable (wgt w)) ∧
      (∀ w a z, IntervalIntegrable (fun r => (wgt w r : ℝ)) volume a z) ∧
      (∀ w r, d ≤ wgt w r ∧ wgt w r ≤ D) ∧
      ∀ᵐ w ∂Y.law x,
        (b w = min (sInf {v : Mass | v ≠ ⊤ ∧
          (Y.process v.toNNReal w < (d : Mass) ∨ (D : Mass) < Y.process v.toNNReal w)}) (T : Mass)) ∧
        ∀ r ∈ Ioo (0 : ℝ) (b w).toReal, Y.process r.toNNReal w = wgt w r := by
  let U : Set Mass := Iio (d : Mass) ∪ Ioi (D : Mass)
  have hU : IsOpen U := isOpen_Iio.union isOpen_Ioi
  have hAdapt (t : Time) : Measurable[F t] (Y.process t) := by
    rw [hF]
    exact (Kyprianou.Ch10.Grey.population_natural_past Y).2.2 t t le_rfl
  obtain ⟨b,hb,hbBound,hbExact⟩ :=
    Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_first_open_entrance_bounded_stop F Y.process hAdapt U hU T
  obtain ⟨H,hH,hHExact⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  have hSec (w : Ω) : Measurable (fun t => H (t,w)) :=
    hH.comp (measurable_id.prodMk measurable_const)
  choose wgt hMeas hInt hBound hExact using
    (fun w : Ω => Kyprianou.Ch10.LampertiRepair.finite_band_population_supplies_clipped_positive_weight (fun t => H (t,w))
      (hSec w) d D hd hdD)
  refine ⟨b,wgt,hb,hbBound,hMeas,hInt,hBound,?_⟩
  filter_upwards [hY x,hHExact x] with w hw hHw
  have hb' : b w = min (sInf {v : Mass | v ≠ ⊤ ∧
      (Y.process v.toNNReal w < (d : Mass) ∨ (D : Mass) < Y.process v.toNNReal w)}) (T : Mass) := by
    simpa only [U,mem_union,mem_Iio,mem_Ioi] using hbExact w hw.1
  refine ⟨hb',?_⟩
  intro r hr
  have hbTop : b w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hbBound w)
  have hrMass : (r.toNNReal : Mass) < b w := by
    calc
      _ < ((b w).toNNReal : Mass) := ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (by
        rw [Real.coe_toNNReal r hr.1.le]
        exact hr.2))
      _ = _ := ENNReal.coe_toNNReal hbTop
  have hOut : ¬ (Y.process r.toNNReal w < (d : Mass) ∨ (D : Mass) < Y.process r.toNNReal w) := by
    intro h
    have H : (r.toNNReal : Mass) ∈ {v : Mass | v ≠ ⊤ ∧
        (Y.process v.toNNReal w < (d : Mass) ∨ (D : Mass) < Y.process v.toNNReal w)} :=
      ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using h⟩
    exact hrMass.not_ge (hb'.le.trans ((min_le_left _ _).trans (sInf_le H)))
  rw [← hHw r.toNNReal]
  exact (hExact w r (hHw _ ▸ le_of_not_gt (fun h => hOut (Or.inl h)))
      (hHw _ ▸ le_of_not_gt (fun h => hOut (Or.inr h)))).symm
