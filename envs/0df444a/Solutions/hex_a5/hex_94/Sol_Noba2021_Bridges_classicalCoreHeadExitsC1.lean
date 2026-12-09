-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreHeadExitsC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:44:31.593366+00:00
-- url     : https://prove2.me/submissions/e1efc893-6a7f-4947-9c65-fc21dd283a0f

import Theorems.hex_5b.hex_bd.Thm_Noba2021_Bridges_coordinateExitMeasurableTest
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_bf.hex_e7.Thm_Noba2021_Bridges_exitDiscountFromTimeOccupation
import Theorems.hex_d3.hex_b6.Thm_Noba2021_Bridges_rawCoreExitClockCharts
import Theorems.hex_2f.hex_b0.Thm_Noba2021_Bridges_classicalCoreUpperExitScaleC1
import Theorems.hex_20.hex_23.Thm_Noba2021_Bridges_classicalCoreKilledClockAndPathMeasurable
import Theorems.hex_99.hex_a8.Thm_Noba2021_Bridges_classicalKilledOccupancyTestReal
import Theorems.hex_90.hex_f5.Thm_Noba2021_Bridges_classicalKilledKernelNonnegative
import Theorems.hex_23.hex_77.Thm_Noba2021_Bridges_competingLowerExitFromOccupation
import Theorems.hex_ec.hex_a3.Thm_Noba2021_Bridges_competingStrictExitDiscountSum
import Theorems.hex_6e.hex_91.Thm_Noba2021_Bridges_killedKernelMassC1
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hL : Noba2018.Periodic.RiskModel L) (q r a : ℝ) (hq : 0<q) (hr : 0<r) (ha : 0<a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W) (hV : IsScaleFunction L (q+r) V)
    (hPos : ∀ t>0, 0<W t) (h0 : ∀ t≤0,W t=0)
    (hC : ContDiffOn ℝ 1 W (Ioi 0)) (hc : Continuous W)
    (hRes : ∀ x∈Ioo 0 a, ∃ U : Measure ℝ,
      IsIntervalKilledResolvent P (shifted L.X x) q a U ∧
        U=(volume.restrict (Icc 0 a)).withDensity (fun y => ENNReal.ofReal (killedIntervalDensity W a x y))) :
    let U (x : ℝ) := firstAbove (shifted L.X x) a
    let D (x : ℝ) := firstBelow (shifted L.X x) 0
    ContDiffOn ℝ 1 (fun x => ∫ ω,if U x ω<D x ω then disc q (U x ω) else 0 ∂P) (Ioo 0 a) ∧
    ContDiffOn ℝ 1 (fun x => ∫ ω,if D x ω<U x ω then disc q (D x ω) else 0 ∂P) (Ioo 0 a) := by
  let U (x : ℝ) := firstAbove (shifted L.X x) a
  let D (x : ℝ) := firstBelow (shifted L.X x) 0
  let u (x : ℝ) (ω : Ω) : ℝ := if U x ω<D x ω then disc q (U x ω) else 0
  let d (x : ℝ) (ω : Ω) : ℝ := if D x ω<U x ω then disc q (D x ω) else 0
  let B (x : ℝ) := ∫ y in Ioo (0:ℝ) a,killedIntervalDensity W a x y ∂volume
  have hU : ContDiffOn ℝ 1 (fun x => ∫ ω,u x ω ∂P) (Ioo 0 a) :=
    Noba2021.Bridges.classicalCoreUpperExitScaleC1 L hL q r a hq hr ha W V hW hV hPos hC
  refine ⟨hU,?_⟩
  have hB : ContDiffOn ℝ 1 B (Ioo 0 a) :=
    Noba2021.Bridges.killedKernelMassC1 a ha W hC hc h0
  have hconst : ContDiffOn ℝ 1 (fun _ : ℝ => (1:ℝ)) (Ioo 0 a) := contDiffOn_const
  refine ((hconst.sub hU).sub ((contDiffOn_const (c:=q)).mul hB)).congr (fun x hx => ?_)
  obtain ⟨μ,hμ,hDen⟩ := hRes x hx
  obtain ⟨hX,hT⟩ := Noba2021.Bridges.classicalCoreKilledClockAndPathMeasurable L a x
  have hP (ω : Ω) : (tauPlus (shifted L.X x) a ω)=U x ω := by
    unfold tauPlus U firstAbove
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,he,hb⟩
      exact ⟨t,ht,hb,he.symm⟩
    · rintro ⟨t,ht,hb,he⟩
      exact ⟨t,ht,he.symm,hb⟩
  have hD (ω : Ω) : (tauMinus (shifted L.X x) 0 ω)=D x ω := by
    unfold tauMinus D firstBelow
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,he,hb⟩
      exact ⟨t,ht,hb,he.symm⟩
    · rintro ⟨t,ht,hb,he⟩
      exact ⟨t,ht,he.symm,hb⟩
  let T (ω : Ω) := min (D x ω) (U x ω)
  let O (ω : Ω) := (1-disc q (T ω))/q
  have hTm : Measurable T := by
    obtain ⟨U',D',hU',hD',he⟩ := Noba2021.Bridges.rawCoreExitClockCharts a x
    let Z (ω : Ω) (t : ℝ≥0) := L.X t ω
    have hm : Measurable Z := measurable_pi_lambda _ (fun t => (L.adapted t).mono (F.le t) le_rfl)
    have hZ (ω : Ω) : U' (Z ω)=U x ω ∧ D' (Z ω)=D x ω := by
      have hh := he (Z ω) (L.rightCont ω)
      exact hh
    simpa only [T,Function.comp_def,(fun w => (hZ w).1),(fun w => (hZ w).2)] using (hD'.comp hm).min (hU'.comp hm)
  have hOm : Measurable O :=
    (measurable_const.sub ((Noba2021.Bridges.discountContinuous q hq).measurable.comp hTm)).div_const _
  have hT₀ := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hO : Integrable O P :=
    Integrable.of_bound hOm.aestronglyMeasurable (1/q) (Eventually.of_forall (fun ω => by
      unfold O
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hT₀ _).2) hq.le)]
      exact div_le_div_of_nonneg_right (by linarith [(hT₀ (T ω)).1]) hq.le))
  have hOE (ω : Ω) : O ω=∫ t in {t : ℝ | 0≤t ∧ (Real.toNNReal t:WithTop ℝ≥0) < T ω},
      Real.exp (-q*t) ∂(volume : Measure ℝ) := by
    have H := Noba2021.Bridges.exitDiscountFromTimeOccupation q hq (T ω)
    apply (div_eq_iff hq.ne').mpr
    linarith
  have hReal := Noba2021.Bridges.classicalKilledOccupancyTestReal P (shifted L.X x) hX a q W hc x μ hμ hDen
    (fun y hy => Noba2021.Bridges.classicalKilledKernelNonnegative L hL q r hq hr W V hW hV hPos h0 a x y hx ⟨hy.1.le,hy.2.le⟩)
    hT (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) hq
  have hOcc : (∫ ω,O ω ∂P)=B x := by
    rw [← show _=B x from (by simpa only [mul_one,hP,hD] using hReal)]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    let S : Set ℝ := {t | (t.toNNReal:WithTop ℝ≥0) < T ω}
    have hS : MeasurableSet S := measurableSet_lt (α:=ℝ≥0∞)
      (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) (measurable_const (a:=(T ω:ℝ≥0∞)))
    have heq : {t : ℝ | 0 ≤ t ∧ (t.toNNReal:WithTop ℝ≥0) < T ω}=Ici (0:ℝ)∩S := rfl
    rw [hOE,heq,← setIntegral_indicator hS]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      by_cases h : t∈S
      · rw [indicator_of_mem h]; exact (if_pos h).symm
      · rw [indicator_of_notMem h]; exact (if_neg h).symm)
  obtain ⟨G,H,hG,hH,hGH⟩ := Noba2021.Bridges.coordinateExitMeasurableTest q a hq
  have hp (ω : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun t => shifted L.X x t ω) (Ici t) t :=
    continuousWithinAt_const.add (L.rightCont ω t)
  have he (ω : Ω) : G (fun t => shifted L.X x t ω)=u x ω ∧ H (fun t => shifted L.X x t ω)=d x ω :=
    hGH _ (hp ω)
  have hM : Measurable (fun ω => fun t => shifted L.X x t ω) := measurable_pi_lambda _ (fun t =>
    measurable_const.add ((L.adapted t).mono (F.le t) le_rfl))
  have hI (F : ℝ → Ω → ℝ) (hF : Measurable (F x))
      (hb : ∀ ω, F x ω∈Icc (0:ℝ) 1) : Integrable (F x) P :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]; exact (hb ω).2))
  have hUi : Integrable (u x) P := hI u
    ((funext fun ω => (he ω).1) ▸ hG.comp hM) (fun ω => by unfold u; split_ifs; exacts [hT₀ _,⟨le_rfl,zero_le_one⟩])
  have hDi : Integrable (d x) P := hI d
    ((funext fun ω => (he ω).2) ▸ hH.comp hM) (fun ω => by unfold d; split_ifs; exacts [hT₀ _,⟨le_rfl,zero_le_one⟩])
  have h := Noba2021.Bridges.competingLowerExitFromOccupation P q hq (u x) (d x) hUi hDi T
    (Eventually.of_forall (fun ω => by
      have hh := Noba2021.Bridges.competingStrictExitDiscountSum
        (fun t => shifted L.X x t ω) q a ha (hp ω)
      have hu : firstAbove (fun t (_ : Unit) => shifted L.X x t ω) a ()=U x ω := rfl
      have hd : firstBelow (fun t (_ : Unit) => shifted L.X x t ω) 0 ()=D x ω := rfl
      dsimp only at hh
      rw [hu,hd] at hh
      simpa only [T,min_comm] using hh)) O hO (Eventually.of_forall hOE)
  rw [hOcc] at h
  exact h
