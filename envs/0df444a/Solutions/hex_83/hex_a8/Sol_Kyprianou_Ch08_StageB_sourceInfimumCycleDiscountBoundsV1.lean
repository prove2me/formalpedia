-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceInfimumCycleDiscountBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:04:05.793363+00:00
-- url     : https://prove2.me/submissions/68e91ff3-ce94-4005-b975-d21071d7f638

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Theorems.hex_14.hex_f8.Thm_Kyprianou_Ch08_StageB_p2m810_lower_restart_finite_truncation
import Theorems.hex_80.hex_5e.Thm_Kyprianou_Ch08_StageB_p2m810_lower_restart_from_truncations
import Theorems.hex_eb.hex_bd.Thm_Kyprianou_Ch08_StageB_infimumCyclePathDiscountBoundsV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem cycleExpectedDiscountMeas (q : ℝ) : Measurable (discountedAt q : ℝ≥0∞ → ℝ) := by
  have hE : Measurable (fun z : ℝ≥0∞ => Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)))
  have hEq : (discountedAt q : ℝ≥0∞ → ℝ) = fun z =>
      if z = ⊤ then 0 else Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

private theorem cycleExpectedDiscountBound (q : ℝ) (hq : 0 ≤ q) (z : ℝ≥0∞) :
    ‖discountedAt q z‖ ≤ 1 := by
  cases z using ENNReal.recTopCoe with
  | top =>
    change |(0 : ℝ)| ≤ 1
    simp
  | coe t =>
    change |Real.exp (-q * (t : ℝ))| ≤ 1
    rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.coe_nonneg

private theorem cycleBelowCadlag (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
  have hn : IsCadlag (fun s => -f s) := by
    intro t
    obtain ⟨y, hy⟩ := (hf t).2
    exact ⟨(hf t).1.neg, ⟨-y, hy.neg⟩⟩
  obtain ⟨B, hB⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn T
  refine ⟨-B, ?_⟩
  rintro z ⟨s, hs, rfl⟩
  have hb : -f s ≤ B := hB ⟨s, hs, rfl⟩
  linarith

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a ε b : ℝ)
    (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hε : 0 < ε) (hb : 0 < b) (hxb : x ≤ b) :
    let C := fun ω =>
      let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := tauMinus (shifted D.X (x+ε)) 0 ω
      let r : ℝ≥0 := match v with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      if u < v then discountedAt q u else
        if v < u then discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω) else 0
    let F := ∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P
    (a ≤ b → (∫ ω, C ω ∂P) ≤ F) ∧ (b+ε ≤ a → F ≤ (∫ ω, C ω ∂P)) := by
  classical
  let u := tauPlus (shifted D.X (x+ε)) (b+ε)
  let v := tauMinus (shifted D.X (x+ε)) 0
  let r : Ω → ℝ≥0 := fun ω => match v ω with | ⊤ => 0 | (s : ℝ≥0) => s
  let U : Ω → ℝ := fun ω => if u ω < v ω then discountedAt q (u ω) else 0
  let L : Ω → ℝ := fun ω => if v ω < u ω then discountedAt q (v ω) *
    discountedAt q (reflectedInfExit (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω) else 0
  let C : Ω → ℝ := fun ω => if u ω < v ω then discountedAt q (u ω) else L ω
  let R : Ω → ℝ := fun ω => discountedAt q (reflectedInfExit D.X x a ω)
  change (a ≤ b → (∫ ω, C ω ∂P) ≤ ∫ ω, R ω ∂P) ∧
    (b+ε ≤ a → (∫ ω, R ω ∂P) ≤ ∫ ω, C ω ∂P)
  obtain ⟨Y, _, hYm, hYc, hYeq⟩ := Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P D.X D.levy
  have hU : AEMeasurable u P := by
    refine (strictUpperClockMeasurableV1 (shifted Y (x+ε)) (fun t => measurable_const.add (hYm t))
      (fun ω t => continuousWithinAt_const.add (hYc ω t).1) (b+ε)).aemeasurable.congr ?_
    filter_upwards [hYeq] with ω hω
    change tauPlus (shifted Y (x+ε)) (b+ε) ω = tauPlus (shifted D.X (x+ε)) (b+ε) ω
    unfold tauPlus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, shifted, hω]
  let Yneg : ℝ≥0 → Ω → ℝ := fun t ω => -shifted Y (x+ε) t ω
  have hV : AEMeasurable v P := by
    refine (strictUpperClockMeasurableV1 Yneg (fun t => (measurable_const.add (hYm t)).neg)
      (fun ω t => (continuousWithinAt_const.add (hYc ω t).1).neg) 0).aemeasurable.congr ?_
    filter_upwards [hYeq] with ω hω
    change tauPlus Yneg 0 ω = tauMinus (shifted D.X (x+ε)) 0 ω
    unfold tauPlus tauMinus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, Yneg, shifted, hω, neg_pos]
  have hUi : Integrable U P := by
    have hUm : AEMeasurable U P := by
      have hSet := nullMeasurableSet_lt hU hV
      have hEq : U = {ω | u ω < v ω}.indicator (fun ω => discountedAt q (u ω)) := by
        funext ω
        rw [Set.indicator_apply]
        rfl
      rw [hEq]
      exact ((cycleExpectedDiscountMeas q).comp_aemeasurable hU).indicator₀ hSet
    apply (integrable_const (1 : ℝ)).mono' hUm.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      by_cases h : u ω < v ω
      · simpa only [U, if_pos h] using cycleExpectedDiscountBound q hq (u ω)
      · simp [U,h]
  have hLi : Integrable L P :=
    (p2m810_lower_restart_from_truncations Ω P D q x a ε b hq ha hx hxa hε hb hxb
      (fun n => p2m810_lower_restart_finite_truncation Ω P D q x a ε b n hq ha hx hxa hε hb hxb)).1
  have hCi : Integrable C P := by
    have hEq : C = fun ω => U ω + L ω := by
      funext ω
      by_cases h : u ω < v ω
      · simp [C,U,L,h,not_lt_of_ge h.le]
      · simp [C,U,L,h]
    rw [hEq]
    exact hUi.add hLi
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable S := hSc.to_subtype
  obtain ⟨hClockM, hClock⟩ := reflectedInfStrictClockCountablePairsV1 S hSd x a ha
  have hRm : AEMeasurable R P := by
    refine (((cycleExpectedDiscountMeas q).comp (hClockM.comp
      (measurable_pi_lambda _ fun s : S => hYm s.1))).aemeasurable).congr ?_
    filter_upwards [hYeq] with ω hω
    have hSpec := hClock (fun t => Y t ω) (fun t => (hYc ω t).1)
      (cycleBelowCadlag (fun t => Y t ω) (hYc ω))
    calc
      _ = discountedAt q (reflectedInfExit (fun t (_ : Unit) => Y t ω) x a ()) := by
        exact congrArg (discountedAt q) hSpec.symm
      _ = R ω := by
        change discountedAt q (reflectedInfExit (fun t (_ : Unit) => Y t ω) x a ()) =
          discountedAt q (reflectedInfExit D.X x a ω)
        congr 1
        unfold reflectedInfExit tauPlus
        congr 1
        ext s
        simp only [Set.mem_ofPred_eq, reflectAtInf, runningInf, hω]
  have hRi : Integrable R P := (integrable_const (1 : ℝ)).mono' hRm.aestronglyMeasurable
    (Eventually.of_forall fun ω => cycleExpectedDiscountBound q hq _)
  have hPath : ∀ᵐ ω ∂P, (a ≤ b → C ω ≤ R ω) ∧ (b+ε ≤ a → R ω ≤ C ω) := by
    filter_upwards [D.levy.cadlag_ae] with ω hω
    have h := infimumCyclePathDiscountBoundsV1 (fun t => D.X t ω)
      (congrFun D.levy.start_zero ω) (fun t => (hω t).1)
      (cycleBelowCadlag (fun t => D.X t ω) hω) q x a ε b hq hx ha hε hxb
    have hr (z : WithTop ℝ≥0) : z.untopD 0 =
        (match z with | ⊤ => (0 : ℝ≥0) | (s : ℝ≥0) => s) := by cases z <;> rfl
    simp only [hr] at h
    convert h using 1 <;> (dsimp [C,L,u,v,r,R,shifted]; congr! 10)
  exact ⟨fun hh => integral_mono_ae hCi hRi (hPath.mono fun _ h => h.1 hh),
    fun hh => integral_mono_ae hRi hCi (hPath.mono fun _ h => h.2 hh)⟩
