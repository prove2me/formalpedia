-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceGridOccupationResetRecurrence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:03:58.043136+00:00
-- url     : https://prove2.me/submissions/286944d3-e195-4398-983a-e56faf486208

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_90.hex_f1.Thm_Kyprianou_Ch08_StageB_source_strict_upper_trace_reward_factor
import Theorems.hex_3f.hex_75.Thm_Kyprianou_Ch08_StageB_impulseOccupationSplitAvram
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

private theorem ite_instance_irrel {α : Type} {p : Prop} (x y : α) (i j : Decidable p) :
    @ite α p i x y = @ite α p j x y :=
  congrArg (fun k => @ite α p k x y) (Subsingleton.elim i j)

/-- The original-law nonnegative occupation recurrence for one delayed
reset. The arbitrary stopped future path reward factors under Lévy restart. -/
theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q x a d c : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) (hd : 0 < d) :
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    let F (z : ℝ) (w : Ω) := K (supImpulseRuin D.X z a d w) (fun t => supImpulseReserve D.X z a d t w)
    let B := shifted D.X (a-x)
    let L (w : Ω) := K (min (tauMinus B 0 w) (tauPlus B (a+d) w)) (fun t => B t w)
    let H (w : Ω) := ENNReal.ofReal (strictUpperCycleDiscount D.X q (a-x) (a+d) w)
    (∫⁻ w, F x w ∂P) = (∫⁻ w, L w ∂P) + (∫⁻ w, H w ∂P) * (∫⁻ w, F 0 w ∂P) := by
  classical
  intro K F B L H
  letI : SFinite positiveTimeLebesgue := by unfold positiveTimeLebesgue; infer_instance
  let e (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  have he : Measurable e := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
  obtain ⟨G,A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hXm (t : ℝ≥0) : Measurable (A.X t) := A.adapted.measurable
  have hAB (w : Ω) (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = A.X s w} := by
    have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => A.X s w)
      (fun s => (A.rightCont w s).tendsto) (fun s => by
        by_cases hs : 0 < s
        · exact A.leftLim w s hs
        · have hz : s=0 := le_antisymm (le_of_not_gt hs) zero_le
          subst s
          have ht : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            (fun t h => (not_lt_of_ge (zero_le : 0 ≤ t)) h)
          exact ⟨0, by simp [ht,nhdsWithin]⟩) t
    obtain ⟨b,hb⟩ := hh
    exact ⟨b,by rintro _ ⟨s,hs,rfl⟩; exact hb ⟨⟨s,zero_le,hs⟩,rfl⟩⟩
  let S : Set (ℝ≥0 → ℝ) := {f | (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}}
  let X (t : ℝ≥0) (f : S) := f.val t
  let R (f : ℝ≥0 → ℝ) := K (supImpulseRuin (fun t (_ : Unit) => f t) 0 a d ())
    (fun t => supImpulseReserve (fun s (_ : Unit) => f s) 0 a d t ())
  have hRm : Measurable (fun f : S => R f.val) := by
    obtain ⟨hM,hC⟩ := impulseReserveAndRuinJoint X 0 a d hd
      (fun t => (measurable_pi_apply t).comp measurable_subtype_coe)
      (fun f => f.property.1) (fun f => f.property.2)
    have h := ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
      (hC.comp measurable_snd)).inter (measurableSet_le (measurable_const (a := c)) hM))
    have hm : Measurable (fun z : ℝ≥0 × S =>
        if (z.1 : ℝ≥0∞) < supImpulseRuin X 0 a d z.2 ∧ c ≤ supImpulseReserve X 0 a d z.1 z.2
        then e z.1 else 0) := Measurable.ite h (he.comp measurable_fst) measurable_const
    convert hm.lintegral_prod_left' (μ := positiveTimeLebesgue) using 1
    funext f
    apply lintegral_congr
    intro t
    simp only [R,K,e,supImpulseRuin,supImpulseReserve,supImpulsePayments,tauMinus,tauPlus,X]
    exact ite_instance_irrel _ _ _ _
  let BA := shifted A.X (a-x)
  let LA (w : Ω) := K (min (tauMinus BA 0 w) (tauPlus BA (a+d) w)) (fun t => BA t w)
  have hAm : Measurable (Function.uncurry BA) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation BA
      (fun t => measurable_const.add (hXm t))
      (fun w t => continuousWithinAt_const.add (A.rightCont w t))
  have hRCA (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => BA s w) (Ici t) t :=
    continuousWithinAt_const.add (A.rightCont w t)
  have hse (t : ℝ≥0) : Measurable (BA t) := measurable_const.add (hXm t)
  have hcA := ((strict_passage_extended_clocks_measurable BA 0 hse hRCA).2).min
    ((strict_passage_extended_clocks_measurable BA (a+d) hse hRCA).1)
  have hLA : Measurable LA := by
    apply Measurable.lintegral_prod_left (μ := positiveTimeLebesgue)
    exact Measurable.ite
      ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst) (hcA.comp measurable_snd)).inter
        (measurableSet_le measurable_const hAm)) (he.comp measurable_fst) measurable_const
  have hL : AEMeasurable L P := hLA.aemeasurable.congr (hAX.mono fun w hw => by
    simp only [LA,L,K,BA,B,tauMinus,tauPlus,shifted,hw])
  let U := tauPlus B (a+d)
  let r (w : Ω) := (U w).untopD (0 : ℝ≥0)
  have hSplit : F x =ᵐ[P] fun w => L w + H w * R (fun t => D.X (r w+t) w - D.X (r w) w) := by
    filter_upwards [hAX] with w hw
    have h := impulseOccupationSplitAvram A hXm q x a d c hx hxa ha hd w (hAB w)
    let Split (g : ℝ≥0 → ℝ) : Prop :=
      let f := fun t (_ : Unit) => g t
      let B₀ := shifted f (a-x)
      let U₀ := tauPlus B₀ (a+d) ()
      let r₀ := U₀.untopD (0 : ℝ≥0)
      K (supImpulseRuin f x a d ()) (fun t => supImpulseReserve f x a d t ()) =
        K (min (tauMinus B₀ 0 ()) U₀) (fun t => B₀ t ()) +
          ENNReal.ofReal (strictUpperCycleDiscount f q (a-x) (a+d) ()) *
            R (fun t => f (r₀+t) () - f r₀ ())
    change Split (fun t => A.X t w) at h
    rw [funext hw] at h
    change Split (fun t => D.X t w)
    exact h
  have hFactor := source_strict_upper_trace_reward_factor Ω P D q (a-x) (a+d) R hRm
  have hR0 (w : Ω) : R (fun t => D.X t w) = F 0 w := by
    simp only [R,F,K,supImpulseRuin,supImpulseReserve,supImpulsePayments,tauMinus,tauPlus]
  rw [lintegral_congr_ae hSplit, lintegral_add_left' hL]
  simp_rw [← hR0]
  exact congrArg ((∫⁻ w, L w ∂P) + ·) hFactor
