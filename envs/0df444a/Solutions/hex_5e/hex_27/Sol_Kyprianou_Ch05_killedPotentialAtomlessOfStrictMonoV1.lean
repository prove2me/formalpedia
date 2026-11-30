-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotentialAtomlessOfStrictMonoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:22.613091+00:00
-- url     : https://prove2.me/submissions/7ecf3f56-a910-4c4f-bb90-1311e918c039

import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hs : ∀ᵐ w ∂P, StrictMono (fun t => Y t w))
    (U : ℝ → Measure ℝ) (hU : IsKilledPotentialFamily P Y death U)
    (x : ℝ) : U 0 {x} = 0  := by
  classical
  obtain ⟨Z,hZ,hYZ,_⟩ := Kyprianou.Ch04.ito43_levy_joint_version P Y hKilled.1.1
  let m : Measure ℝ := volume.restrict (Ici 0)
  let F : ℝ × Omega → ENNReal := fun p =>
    if Z p.1.toNNReal p.2 = x then 1 else 0
  have hm : Measurable (fun p : ℝ × Omega => Z p.1.toNNReal p.2) :=
    hZ.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hF : Measurable F := Measurable.ite (measurableSet_eq_fun hm measurable_const)
    measurable_const measurable_const
  rw [(hU 0 le_rfl).2 _ (measurableSet_singleton x)]
  have hle : (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-0*t)) *
      P {w | (t.toNNReal : WithTop NNReal) < death w ∧ Y t.toNNReal w ∈ ({x}:Set ℝ)} ∂volume)
      ≤ ∫⁻ t, ∫⁻ w, F (t,w) ∂P ∂m := by
    apply lintegral_mono
    intro t
    simp only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul]
    have hsub : ∀ᵐ w ∂P, w ∈ {w | (t.toNNReal : WithTop NNReal) < death w ∧
        Y t.toNNReal w ∈ ({x}:Set ℝ)} → w ∈ {w | Z t.toNNReal w = x} := by
      filter_upwards [hYZ] with w hw h
      have hval : Y t.toNNReal w = x := h.2
      change Z t.toNNReal w = x
      rw [hw]
      exact hval
    have hM : MeasurableSet {w | Z t.toNNReal w = x} :=
      measurableSet_eq_fun (hm.comp (measurable_const.prodMk measurable_id)) measurable_const
    refine (measure_mono_ae hsub).trans_eq ?_
    change P {w | Z t.toNNReal w = x} =
      ∫⁻ w, {w | Z t.toNNReal w = x}.indicator (fun _ => (1:ENNReal)) w ∂P
    rw [lintegral_indicator_const hM,one_mul]
  have hzero : (∫⁻ t, ∫⁻ w, F (t,w) ∂P ∂m) = 0 := by
    rw [lintegral_lintegral_swap hF.aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hs,hYZ] with w hw hz
    let B : Set ℝ := {t | Z t.toNNReal w = x}
    have hB : MeasurableSet B :=
      measurableSet_eq_fun (hm.comp (measurable_id.prodMk measurable_const)) measurable_const
    have hsub : (B ∩ Ici 0).Subsingleton := by
      intro a ha b hb
      have hea : Y a.toNNReal w = x := by rw [← hz]; exact ha.1
      have heb : Y b.toNNReal w = x := by rw [← hz]; exact hb.1
      have he := hw.injective (hea.trans heb.symm)
      have := congrArg (fun z : NNReal => (z:ℝ)) he
      simpa [Real.coe_toNNReal _ ha.2,Real.coe_toNNReal _ hb.2] using this
    change (∫⁻ t, B.indicator (fun _ => (1:ENNReal)) t ∂m) = 0
    rw [lintegral_indicator_const hB,one_mul,Measure.restrict_apply hB]
    exact hsub.measure_zero volume
  exact le_antisymm (hle.trans_eq hzero) bot_le
