-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceLowerRestartFiniteOnCompleteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:40:22.714523+00:00
-- url     : https://prove2.me/submissions/18dc5324-ec0e-4873-801e-6038080a84ab

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Theorems.hex_9a.hex_75.Thm_Kyprianou_Ch08_StageB_levyRestartBoundedStoppedRewardV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped Classical NNReal ENNReal
set_option autoImplicit false

private theorem finiteDiscountMeas (q : ℝ) : Measurable (discountedAt q : WithTop ℝ≥0 → ℝ) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)))
  have hEq : discountedAt q = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-q * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

private theorem finiteDiscountBounds (q : ℝ) (hq : 0 ≤ q) (z : WithTop ℝ≥0) :
    0 ≤ discountedAt q z ∧ discountedAt q z ≤ 1 := by
  cases z with
  | top => simp [discountedAt]
  | coe t =>
    change 0 ≤ Real.exp (-q * (t : ℝ)) ∧ Real.exp (-q * (t : ℝ)) ≤ 1
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.coe_nonneg)⟩

private theorem boundedBelowCadlag (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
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
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P)
    (q x a ε b : ℝ) (n : ℕ) (hq : 0 ≤ q) (ha : 0 < a) :
    let u := tauPlus (shifted D.X (x+ε)) (b+ε)
    let v := tauMinus (shifted D.X (x+ε)) 0
    let r : Ω → ℝ≥0 := fun ω => match v ω with
      | ⊤ => 0
      | (s : ℝ≥0) => s
    let lowerN := fun ω =>
      if v ω < u ω ∧ v ω ≤ n then
        discountedAt q (v ω) * discountedAt q (reflectedInfExit
          (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω)
      else 0
    let weightN := fun ω =>
      if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
    let reward := fun ω => discountedAt q (reflectedInfExit D.X 0 a ω)
    Integrable lowerN P ∧ Integrable weightN P ∧ Integrable reward P ∧
      (∫ ω, lowerN ω ∂P) = (∫ ω, weightN ω ∂P) * (∫ ω, reward ω ∂P) := by
  classical
  obtain ⟨F, hF, _, hNull, hPast⟩ := sourceCompletedNaturalGOUFiltrationV1 Ω P D
  have : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  let u := tauPlus (shifted D.X (x+ε)) (b+ε)
  let v := tauMinus (shifted D.X (x+ε)) 0
  let r (ω : Ω) : ℝ≥0 := (v ω).untopD 0
  let Y (ω : Ω) (t : ℝ≥0) : ℝ := D.X (r ω + t) ω - D.X (r ω) ω
  let H (ω : Ω) : ℝ := if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
  let L (ω : Ω) : ℝ := if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) *
    discountedAt q (reflectedInfExit (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω) else 0
  let Q (ω : Ω) : ℝ := discountedAt q (reflectedInfExit D.X 0 a ω)
  have hU : MeasureTheory.IsStoppingTime F u :=
    strictPassageStoppingTimeWithPastNullSetsV1 P F (shifted D.X (x+ε)) (b+ε)
      (fun s t h => measurable_const.add (hPast s t h)) hNull
      (D.levy.cadlag_ae.mono fun ω h t => continuousWithinAt_const.add (h t).1)
  let Xneg : ℝ≥0 → Ω → ℝ := fun t ω => -shifted D.X (x+ε) t ω
  have hvEq : tauPlus Xneg 0 = v := by
    funext ω
    change tauPlus Xneg 0 ω = tauMinus (shifted D.X (x+ε)) 0 ω
    unfold tauPlus tauMinus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, Xneg, neg_pos]
  have hV : MeasureTheory.IsStoppingTime F v := by
    rw [← hvEq]
    exact strictPassageStoppingTimeWithPastNullSetsV1 P F Xneg 0
      (fun s t h => (measurable_const.add (hPast s t h)).neg) hNull
      (D.levy.cadlag_ae.mono fun ω h t => (continuousWithinAt_const.add (h t).1).neg)
  have hSet : MeasurableSet[hV.measurableSpace] {ω | v ω < u ω ∧ v ω ≤ (n : WithTop ℝ≥0)} := by
    simpa only [← Set.ofPred_and, Set.compl_ofPred, not_le, WithTop.coe_natCast] using
      (MeasureTheory.IsStoppingTime.measurableSet_stopping_time_le hU hV).compl.inter
        (hV.measurableSet_le' (n : ℝ≥0))
  have hH : Measurable[hV.measurableSpace] H :=
    Measurable.ite hSet ((finiteDiscountMeas q).comp hV.measurable) measurable_const
  have hHB (ω : Ω) : 0 ≤ H ω ∧ H ω ≤ 1 := by
    by_cases h : v ω < u ω ∧ v ω ≤ (n : WithTop ℝ≥0)
    · simpa only [H, if_pos h] using finiteDiscountBounds q hq (v ω)
    · simp [H, h]
  have hHz (ω : Ω) (h : v ω = ⊤) : H ω = 0 := by simp [H, h]
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable S := hSc.to_subtype
  obtain ⟨hRm, hRs⟩ := reflectedInfStrictClockCountablePairsV1 S hSd 0 a ha
  let C : (S → ℝ) → WithTop ℝ≥0 := fun z =>
    ⨅ v : S, if 0 < v.1 ∧ (a < z v + 0 ∨ ∃ u : S, u.1 < v.1 ∧ a < z v - z u) then
      (v.1 : WithTop ℝ≥0) else ⊤
  let proj : (ℝ≥0 → ℝ) → S → ℝ := fun f s => f s.1
  let R : (ℝ≥0 → ℝ) → ℝ := fun f => discountedAt q (C (proj f))
  have hR : Measurable R := (finiteDiscountMeas q).comp
    (hRm.comp (measurable_pi_lambda _ fun s => measurable_pi_apply s.1))
  have hRB (f : ℝ≥0 → ℝ) : 0 ≤ R f ∧ R f ≤ 1 := finiteDiscountBounds q hq _
  have hSpec (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
      (hbf : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) :
      R f = discountedAt q (reflectedInfExit (fun t (_ : Unit) => f t) 0 a ()) :=
    congrArg (discountedAt q) (hRs f hrc hbf).symm
  have hXm (t : ℝ≥0) : Measurable (D.X t) := (hPast t t le_rfl).mono (F.le t) le_rfl
  have hFactor := levyRestartBoundedStoppedRewardV1 P F D.X D.levy hF hXm v hV H hH hHB hHz R hR hRB
  have hRes : (fun ω => H ω * R (Y ω)) =ᵐ[P] L := by
    filter_upwards [D.levy.cadlag_ae] with ω hω
    have hb (T : ℝ≥0) : BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = Y ω s} := by
      obtain ⟨b, hb⟩ := boundedBelowCadlag (fun s => D.X s ω) hω (r ω + T)
      refine ⟨b - D.X (r ω) ω, ?_⟩
      rintro z ⟨s, hs, rfl⟩
      exact sub_le_sub_right (hb ⟨r ω + s, add_le_add le_rfl hs, rfl⟩) _
    have hc (t : ℝ≥0) : ContinuousWithinAt (Y ω) (Ici t) t :=
      ((hω (r ω+t)).1.comp (continuous_const.add continuous_id).continuousWithinAt
        (fun s hs => add_le_add le_rfl (show t ≤ s from hs))).sub continuousWithinAt_const
    rw [hSpec (Y ω) hc hb]
    have hExit : reflectedInfExit (fun t (_ : Unit) => Y ω t) 0 a () =
        reflectedInfExit (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω := rfl
    rw [hExit]
    by_cases h : v ω < u ω ∧ v ω ≤ (n : WithTop ℝ≥0) <;> simp [H, L, h]
  have hQ : (fun ω => R (fun s => D.X s ω)) =ᵐ[P] Q := by
    filter_upwards [D.levy.cadlag_ae] with ω hω
    exact hSpec (fun s => D.X s ω) (fun t => (hω t).1)
      (boundedBelowCadlag (fun s => D.X s ω) hω)
  have hHi : Integrable H P := (integrable_const (1 : ℝ)).mono'
    (hH.mono hV.measurableSpace_le le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hHB ω).1] using (hHB ω).2)
  have hQi : Integrable Q P := by
    apply Integrable.congr _ hQ
    exact (integrable_const (1 : ℝ)).mono'
      (hR.comp (measurable_pi_lambda _ hXm)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        have hh := hRB (fun t => D.X t ω)
        simpa only [Real.norm_eq_abs, abs_of_nonneg hh.1] using hh.2)
  have hReq (ω : Ω) : (match v ω with | ⊤ => (0 : ℝ≥0) | (s : ℝ≥0) => s) = r ω := by
    dsimp [r]
    cases v ω <;> rfl
  dsimp only
  simp only [show (fun ω => tauPlus (shifted D.X (x+ε)) (b+ε) ω) = u from rfl,
    show (fun ω => tauMinus (shifted D.X (x+ε)) 0 ω) = v from rfl, hReq]
  change Integrable L P ∧ Integrable H P ∧ Integrable Q P ∧
    (∫ ω, L ω ∂P) = (∫ ω, H ω ∂P) * (∫ ω, Q ω ∂P)
  refine ⟨hFactor.1.congr hRes, hHi, hQi, ?_⟩
  rw [← integral_congr_ae hRes, ← integral_congr_ae hQ]
  exact hFactor.2
