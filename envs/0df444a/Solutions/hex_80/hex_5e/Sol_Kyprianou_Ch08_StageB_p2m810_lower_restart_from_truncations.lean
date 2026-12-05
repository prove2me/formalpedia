-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_lower_restart_from_truncations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:31:45.584162+00:00
-- url     : https://prove2.me/submissions/7599b9ea-8327-487a-a62f-2c03d555dfbf

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem truncDiscountMeasurable (q : ℝ) :
    Measurable (discountedAt q : WithTop ℝ≥0 → ℝ) := by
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

private theorem truncDiscountBounds (q : ℝ) (hq : 0 ≤ q) (z : WithTop ℝ≥0) :
    0 ≤ discountedAt q z ∧ discountedAt q z ≤ 1 := by
  cases z with
  | top => simp [discountedAt]
  | coe t =>
    change 0 ≤ Real.exp (-q * (t : ℝ)) ∧ Real.exp (-q * (t : ℝ)) ≤ 1
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.coe_nonneg)⟩

private theorem lowerRestartLimit {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (u v : Ω → WithTop ℝ≥0) (hu : AEMeasurable u P) (hv : AEMeasurable v P)
    (q : ℝ) (hq : 0 ≤ q) (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) (C : ℝ)
    (hfin : ∀ n : ℕ,
      let lowerN := fun ω => if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) * Z ω else 0
      let weightN := fun ω => if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
      Integrable lowerN P ∧ (∫ ω, lowerN ω ∂P) = (∫ ω, weightN ω ∂P) * C) :
    let lower := fun ω => if v ω < u ω then discountedAt q (v ω) * Z ω else 0
    let weight := fun ω => if v ω < u ω then discountedAt q (v ω) else 0
    Integrable lower P ∧ (∫ ω, lower ω ∂P) = (∫ ω, weight ω ∂P) * C := by
  dsimp only
  let low : Ω → ℝ := fun ω => if v ω < u ω then discountedAt q (v ω) * Z ω else 0
  let w : Ω → ℝ := fun ω => if v ω < u ω then discountedAt q (v ω) else 0
  let L (n : ℕ) (ω : Ω) : ℝ := if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) * Z ω else 0
  let W (n : ℕ) (ω : Ω) : ℝ := if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
  have hEvent (ω : Ω) : ∀ᶠ n : ℕ in atTop,
      L n ω = low ω ∧ W n ω = w ω := by
    by_cases h : v ω < u ω
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : v ω ≤ (n : WithTop ℝ≥0) := by
        rw [← ht]
        exact_mod_cast hN.trans (Nat.cast_le.mpr hn : (N : ℝ) ≤ (n : ℝ))
      simp [L, W, low, w, h, hle]
    · exact Eventually.of_forall fun n => by simp [L, W, low, w, h]
  have hLlim (ω : Ω) : Tendsto (fun n => L n ω) atTop (𝓝 (low ω)) :=
    tendsto_const_nhds.congr' ((hEvent ω).mono fun _ h => h.1.symm)
  have hWlim (ω : Ω) : Tendsto (fun n => W n ω) atTop (𝓝 (w ω)) :=
    tendsto_const_nhds.congr' ((hEvent ω).mono fun _ h => h.2.symm)
  have hLm (n : ℕ) : AEStronglyMeasurable (L n) P := (hfin n).1.aestronglyMeasurable
  have hWm (n : ℕ) : AEStronglyMeasurable (W n) P := by
    have hSet : NullMeasurableSet {ω | v ω < u ω ∧ v ω ≤ (n : WithTop ℝ≥0)} P :=
      (nullMeasurableSet_lt hv hu).inter (nullMeasurableSet_le hv aemeasurable_const)
    have hW : W n = {ω | v ω < u ω ∧ v ω ≤ (n : WithTop ℝ≥0)}.indicator
        (fun ω => discountedAt q (v ω)) := by
      funext ω
      rw [Set.indicator_apply]
      rfl
    rw [hW]
    exact (((truncDiscountMeasurable q).comp_aemeasurable hv).indicator₀ hSet).aestronglyMeasurable
  have hp (ω : Ω) : 0 ≤ discountedAt q (v ω) * Z ω ∧ discountedAt q (v ω) * Z ω ≤ 1 := by
    have hz := hZ ω
    have hd := truncDiscountBounds q hq (v ω)
    exact ⟨mul_nonneg hd.1 hz.1,
      (mul_le_mul_of_nonneg_right hd.2 hz.1).trans (by simpa only [one_mul] using hz.2)⟩
  have hlowNorm (ω : Ω) : ‖low ω‖ ≤ 1 := by
    by_cases h : v ω < u ω
    · simpa only [low, if_pos h, Real.norm_eq_abs, abs_of_nonneg (hp ω).1] using (hp ω).2
    · simp [low, h]
  have hLnorm (n : ℕ) (ω : Ω) : ‖L n ω‖ ≤ 1 := by
    by_cases h : v ω < u ω ∧ v ω ≤ (n : WithTop ℝ≥0)
    · simpa only [L, if_pos h, Real.norm_eq_abs, abs_of_nonneg (hp ω).1] using (hp ω).2
    · simp [L, h]
  have hWnorm (n : ℕ) (ω : Ω) : ‖W n ω‖ ≤ 1 := by
    have hB := truncDiscountBounds q hq (v ω)
    by_cases h : v ω < u ω ∧ v ω ≤ (n : WithTop ℝ≥0)
    · simpa only [W, if_pos h, Real.norm_eq_abs, abs_of_nonneg hB.1] using hB.2
    · simp [W, h]
  have hLInt := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    hLm (integrable_const 1) (fun n => Eventually.of_forall (hLnorm n)) (Eventually.of_forall hLlim)
  have hWInt := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    hWm (integrable_const 1) (fun n => Eventually.of_forall (hWnorm n)) (Eventually.of_forall hWlim)
  have hInt : Integrable low P := (integrable_const (1 : ℝ)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hLm (Eventually.of_forall hLlim))
    (Eventually.of_forall hlowNorm)
  refine ⟨hInt, tendsto_nhds_unique hLInt ?_⟩
  exact (hWInt.mul_const C).congr' (Eventually.of_forall fun n => (hfin n).2.symm)


theorem solution
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (q x a ε b : ℝ)
    (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hε : 0 < ε) (hb : 0 < b) (hxb : x ≤ b)
    (hfin : ∀ n : ℕ,
      let u := fun ω => tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := fun ω => tauMinus (shifted D.X (x+ε)) 0 ω
      let r : Ω → ℝ≥0 := fun ω => match v ω with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      let lowerN := fun ω =>
        if v ω < u ω ∧ v ω ≤ n then
          discountedAt q (v ω) *
            discountedAt q (reflectedInfExit
              (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω)
        else 0
      let weightN := fun ω =>
        if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
      Integrable lowerN P ∧
        (∫ ω, lowerN ω ∂P) =
          (∫ ω, weightN ω ∂P) *
            (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P)) :
    let lower := fun ω =>
      let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := tauMinus (shifted D.X (x+ε)) 0 ω
      let r : ℝ≥0 := match v with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      if v < u then
        discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
      else 0
    Integrable lower P ∧
      (∫ ω, lower ω ∂P) =
        downBeforeUpExpectation P D.X q (x+ε) (b+ε) *
          (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P) := by
  obtain ⟨Y, _, hYm, hYc, hYeq⟩ :=
    Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P D.X D.levy
  let u := tauPlus (shifted D.X (x+ε)) (b+ε)
  let v := tauMinus (shifted D.X (x+ε)) 0
  let r : Ω → ℝ≥0 := fun ω => match v ω with
    | ⊤ => 0
    | (s : ℝ≥0) => s
  have hU : AEMeasurable u P := by
    refine (Kyprianou.Ch08.StageB.strictUpperClockMeasurableV1 (shifted Y (x+ε))
      (fun t => measurable_const.add (hYm t))
      (fun ω t => continuousWithinAt_const.add (hYc ω t).1) (b+ε)).aemeasurable.congr ?_
    filter_upwards [hYeq] with ω hω
    change tauPlus (shifted Y (x+ε)) (b+ε) ω = tauPlus (shifted D.X (x+ε)) (b+ε) ω
    unfold tauPlus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, shifted, hω]
  let Yneg : ℝ≥0 → Ω → ℝ := fun t ω => -shifted Y (x+ε) t ω
  have hV : AEMeasurable v P := by
    refine (Kyprianou.Ch08.StageB.strictUpperClockMeasurableV1 Yneg
      (fun t => (measurable_const.add (hYm t)).neg)
      (fun ω t => (continuousWithinAt_const.add (hYc ω t).1).neg) 0).aemeasurable.congr ?_
    filter_upwards [hYeq] with ω hω
    change tauPlus Yneg 0 ω = tauMinus (shifted D.X (x+ε)) 0 ω
    unfold tauPlus tauMinus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq, Yneg, shifted, hω, neg_pos]
  unfold downBeforeUpExpectation
  exact lowerRestartLimit P u v hU hV q hq
    (fun ω => discountedAt q (reflectedInfExit (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω))
    (fun ω => truncDiscountBounds q hq _) _ hfin
