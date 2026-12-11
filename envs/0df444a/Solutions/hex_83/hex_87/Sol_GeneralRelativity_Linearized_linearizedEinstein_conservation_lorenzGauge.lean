-- Prove2me | solution 1 for GeneralRelativity.Linearized.linearizedEinstein_conservation_lorenzGauge
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-11T17:04:03.729048+00:00
-- url     : https://prove2.me/submissions/354fb0c0-a1cb-4529-a446-569cc3191157

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized GeneralRelativity.Metrics GeneralRelativity

theorem solution (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x)
    (hgauge : ∀ᶠ y in nhds x, ∀ j, IsLorenzGauge P y j) (ν : Fin 4) :
    ∑ μ : Fin 4, minkowskiMetric4 μ μ *
      CoordinateCurvature.coordDeriv μ (fun y => linearizedEinstein P y μ ν) x = 0 := by
  -- === Regolarità C3 ===
  have hP3 : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x := hP
  have htr3 : ContDiffAt ℝ 3 (fun z => perturbationTrace (P.h z)) x := by
    simp only [perturbationTrace, metricTrace_minkowski, Fin.sum_univ_four]
    exact ((((contDiffAt_const.mul (hP3 0 0)).add (contDiffAt_const.mul (hP3 1 1))).add
      (contDiffAt_const.mul (hP3 2 2))).add (contDiffAt_const.mul (hP3 3 3)))
  have hbar3 : ∀ i j, ContDiffAt ℝ 3 (fun z => P.traceReversed.h z i j) x := by
    intro i j
    show ContDiffAt ℝ 3 (fun z => Linearized.traceReversed (P.h z) i j) x
    simp only [traceReversed_apply]
    exact (hP3 i j).sub (contDiffAt_const.mul htr3)
  -- C3 su un intorno di x
  have hPnb : ∀ᶠ y in nhds x, ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) y := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact (hP a b).eventually (by simp)
  have hbarnb : ∀ᶠ y in nhds x, ∀ i j, ContDiffAt ℝ 3 (fun z => P.traceReversed.h z i j) y := by
    filter_upwards [hPnb] with y hy
    intro i j
    show ContDiffAt ℝ 3 (fun z => Linearized.traceReversed (P.h z) i j) y
    simp only [traceReversed_apply]
    have htry : ContDiffAt ℝ 3 (fun z => perturbationTrace (P.h z)) y := by
      simp only [perturbationTrace, metricTrace_minkowski, Fin.sum_univ_four]
      exact ((((contDiffAt_const.mul (hy 0 0)).add (contDiffAt_const.mul (hy 1 1))).add
        (contDiffAt_const.mul (hy 2 2))).add (contDiffAt_const.mul (hy 3 3)))
    exact (hy i j).sub (contDiffAt_const.mul htry)
  -- differenziabilità (campo) di ∂_a∂_a h̄ e ∂_a∂_μ h̄ in x
  have hdd : ∀ a i j, DifferentiableAt ℝ (fun w => CoordinateCurvature.coordDeriv a
      (CoordinateCurvature.coordDeriv a (fun z => P.traceReversed.h z i j)) w) x :=
    fun a i j => CoordinateCurvature.coordDeriv_differentiableAt a (CoordinateCurvature.contDiffAt_coordDeriv a (hbar3 i j))
  have hdd' : ∀ a μ : Fin 4, DifferentiableAt ℝ (fun w => CoordinateCurvature.coordDeriv a
      (CoordinateCurvature.coordDeriv μ (fun z => P.traceReversed.h z μ ν)) w) x :=
    fun a μ => CoordinateCurvature.coordDeriv_differentiableAt a (CoordinateCurvature.contDiffAt_coordDeriv μ (hbar3 μ ν))
  -- helper: diff di campo (in un punto p) ⇒ diff della slice
  have sliceP : ∀ (p : Fin 4 → ℝ) (μ : Fin 4) (g : (Fin 4 → ℝ) → ℝ), DifferentiableAt ℝ g p →
      DifferentiableAt ℝ (fun s => g (Function.update p μ s)) (p μ) := by
    intro p μ g hg
    have hupd : DifferentiableAt ℝ (fun s : ℝ => Function.update p μ s) (p μ) := by
      apply differentiableAt_pi.2
      intro i
      by_cases h : i = μ
      · subst h; simp only [Function.update_self]; exact differentiableAt_id
      · simp only [Function.update_of_ne h]; exact differentiableAt_const _
    have hg' : DifferentiableAt ℝ g (Function.update p μ (p μ)) := by
      rw [Function.update_eq_self]; exact hg
    exact hg'.comp (p μ) hupd
  -- === Riscrittura in gauge: linearizedEinstein = -1/2 □ h̄ ===
  have hC2x : P.IsC2At x := fun a b => (hP a b).of_le (by norm_num)
  have hC2 : ∀ᶠ y in nhds x, P.IsC2At y := hC2x.eventually
  have hg2 : ∀ᶠ y in nhds x, ∀ᶠ z in nhds y, ∀ j, IsLorenzGauge P z j := hgauge.eventually_nhds
  have hrw : ∀ μ : Fin 4, CoordinateCurvature.coordDeriv μ (fun y => linearizedEinstein P y μ ν) x
      = CoordinateCurvature.coordDeriv μ
        (fun y => -(1/2) * minkowskiDalembertian (fun z => P.traceReversed.h z μ ν) y) x := by
    intro μ
    refine CoordinateCurvature.coordDeriv_congr_nhds μ x ?_
    filter_upwards [hC2, hg2] with y hC2y hgy
    exact linearizedEinstein_lorenz_gauge P y hC2y hgy μ ν
  simp_rw [hrw]
  -- === □(div_ν) x = 0 (gauge su intorno) ===
  have hdiv0 : (fun y => lorenzDivergence P y ν) =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
    filter_upwards [hgauge] with y hy using hy ν
  have hbox0 : minkowskiDalembertian (fun y => lorenzDivergence P y ν) x = 0 := by
    simp only [minkowskiDalembertian]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hinner : CoordinateCurvature.coordDeriv a (fun y => lorenzDivergence P y ν) =ᶠ[nhds x]
        (fun _ => (0:ℝ)) := by
      filter_upwards [hdiv0.eventually_nhds] with y hy
      rw [CoordinateCurvature.coordDeriv_congr_nhds a y hy, CoordinateCurvature.coordDeriv_const]
    rw [CoordinateCurvature.coordDeriv_congr_nhds a x hinner, CoordinateCurvature.coordDeriv_const,
      mul_zero]
  -- === commutazione delle derivate terze ===
  have hcomm : ∀ μ a : Fin 4,
      CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv a
        (CoordinateCurvature.coordDeriv a (fun z => P.traceReversed.h z μ ν))) x
      = CoordinateCurvature.coordDeriv a (CoordinateCurvature.coordDeriv a
        (CoordinateCurvature.coordDeriv μ (fun z => P.traceReversed.h z μ ν))) x := by
    intro μ a
    have hf3 := hbar3 μ ν
    rw [CoordinateCurvature.coordDeriv_comm μ a (CoordinateCurvature.contDiffAt_coordDeriv a hf3)]
    have hev : CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv a
          (fun z => P.traceReversed.h z μ ν))
        =ᶠ[nhds x] CoordinateCurvature.coordDeriv a (CoordinateCurvature.coordDeriv μ
          (fun z => P.traceReversed.h z μ ν)) := by
      have hf2n : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 (fun z => P.traceReversed.h z μ ν) y := by
        filter_upwards [hbarnb] with y hy using (hy μ ν).of_le (by norm_num)
      filter_upwards [hf2n] with y hy
      exact CoordinateCurvature.coordDeriv_comm μ a hy
    rw [CoordinateCurvature.coordDeriv_congr_nhds a x hev]
  -- === LHS = -(1/2) * ∑μ∑a η μμ (η aa ∂_μ∂_a∂_a h̄) ===
  have hLHS : (∑ μ : Fin 4, minkowskiMetric4 μ μ * CoordinateCurvature.coordDeriv μ
        (fun y => -(1/2) * minkowskiDalembertian (fun z => P.traceReversed.h z μ ν) y) x)
      = -(1/2) * ∑ μ : Fin 4, ∑ a : Fin 4, minkowskiMetric4 μ μ * (minkowskiMetric4 a a *
          CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv a
            (CoordinateCurvature.coordDeriv a (fun z => P.traceReversed.h z μ ν))) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [CoordinateCurvature.coordDeriv_const_mul μ (-(1/2))]
    have hexp : CoordinateCurvature.coordDeriv μ
          (fun y => minkowskiDalembertian (fun z => P.traceReversed.h z μ ν) y) x
        = ∑ a : Fin 4, minkowskiMetric4 a a *
            CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv a
              (CoordinateCurvature.coordDeriv a (fun z => P.traceReversed.h z μ ν))) x := by
      simp only [minkowskiDalembertian]
      rw [CoordinateCurvature.coordDeriv_sum μ (fun a => fun y => minkowskiMetric4 a a *
        CoordinateCurvature.coordDeriv a (CoordinateCurvature.coordDeriv a
          (fun z => P.traceReversed.h z μ ν)) y) x ?_]
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [CoordinateCurvature.coordDeriv_const_mul μ (minkowskiMetric4 a a)]
      · intro a
        exact sliceP x μ _ ((differentiableAt_const _).mul (hdd a μ ν))
    rw [hexp]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  -- === □(div) = ∑a∑μ η aa (η μμ ∂_a∂_a∂_μ h̄) ===
  have hRHS : minkowskiDalembertian (fun y => lorenzDivergence P y ν) x
      = ∑ a : Fin 4, ∑ μ : Fin 4, minkowskiMetric4 a a * (minkowskiMetric4 μ μ *
          CoordinateCurvature.coordDeriv a (CoordinateCurvature.coordDeriv a
            (CoordinateCurvature.coordDeriv μ (fun z => P.traceReversed.h z μ ν))) x) := by
    simp only [minkowskiDalembertian]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hdnb : ∀ μ : Fin 4, ∀ᶠ y in nhds x, DifferentiableAt ℝ
        (fun w => CoordinateCurvature.coordDeriv μ (fun z => P.traceReversed.h z μ ν) w) y := by
      intro μ
      filter_upwards [hbarnb] with y hy
      exact CoordinateCurvature.coordDeriv_differentiableAt μ ((hy μ ν).of_le (by norm_num))
    have hev1 : CoordinateCurvature.coordDeriv a (fun y => lorenzDivergence P y ν)
        =ᶠ[nhds x] (fun y => ∑ μ : Fin 4, minkowskiMetric4 μ μ *
          CoordinateCurvature.coordDeriv a (CoordinateCurvature.coordDeriv μ
            (fun z => P.traceReversed.h z μ ν)) y) := by
      have hslicenb : ∀ᶠ y in nhds x, ∀ μ : Fin 4, DifferentiableAt ℝ
          (fun s => (fun w => minkowskiMetric4 μ μ *
            CoordinateCurvature.coordDeriv μ (fun z => P.traceReversed.h z μ ν) w)
            (Function.update y a s)) (y a) := by
        rw [Filter.eventually_all]
        intro μ
        filter_upwards [hdnb μ] with y hy
        exact sliceP y a _ ((differentiableAt_const _).mul hy)
      filter_upwards [hslicenb] with y hy
      show CoordinateCurvature.coordDeriv a (fun y' => ∑ μ : Fin 4, minkowskiMetric4 μ μ *
        CoordinateCurvature.coordDeriv μ (fun z => P.traceReversed.h z μ ν) y') y = _
      rw [CoordinateCurvature.coordDeriv_sum a (fun μ => fun w => minkowskiMetric4 μ μ *
        CoordinateCurvature.coordDeriv μ (fun z => P.traceReversed.h z μ ν) w) y hy]
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      rw [CoordinateCurvature.coordDeriv_const_mul a (minkowskiMetric4 μ μ)]
    rw [CoordinateCurvature.coordDeriv_congr_nhds a x hev1]
    rw [CoordinateCurvature.coordDeriv_sum a (fun μ => fun w => minkowskiMetric4 μ μ *
      CoordinateCurvature.coordDeriv a (CoordinateCurvature.coordDeriv μ
        (fun z => P.traceReversed.h z μ ν)) w) x ?_]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      rw [CoordinateCurvature.coordDeriv_const_mul a (minkowskiMetric4 μ μ)]
    · intro μ
      exact sliceP x a _ ((differentiableAt_const _).mul (hdd' a μ))
  -- === combina ===
  rw [hLHS]
  have hswap : (∑ μ : Fin 4, ∑ a : Fin 4, minkowskiMetric4 μ μ * (minkowskiMetric4 a a *
        CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv a
          (CoordinateCurvature.coordDeriv a (fun z => P.traceReversed.h z μ ν))) x))
      = minkowskiDalembertian (fun y => lorenzDivergence P y ν) x := by
    rw [hRHS, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun μ _ => ?_))
    rw [hcomm μ a]; ring
  rw [hswap, hbox0, mul_zero]
