-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedPointIntegrableComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:36:22.39373+00:00
-- url     : https://prove2.me/submissions/7472aea5-8860-4dee-8c3a-d5a275688c35

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_e5.hex_0a.Thm_universalRawPathPositivePointCandidateV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch03 Kyprianou.Ch08
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

private theorem discountMeas (p : ℝ) : Measurable (discountedAt p) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0)))
  have hEq : discountedAt p = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

/-- The nonnegative-discount payoff of the actual point clock on a
    complete Lévy space is integrable and bounded by one. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hM : ∀ t, Measurable (X t)) (p x : ℝ) (hp : 0 ≤ p) :
    Integrable (fun w => discountedAt p (hitNegative X x w)) P := by
  obtain ⟨J,hJ,_,hExact⟩ := universalRawPathPositivePointCandidateV1
  obtain ⟨F,hF⟩ := completedNaturalFiltrationExistsV1 P X hM
  have hFC := completedNaturalLevyFiltrationRightContinuous P X hX F hF
  have hRc : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t :=
    hX.cadlag_ae.mono fun w hw t => (hw t).1
  let T : Ω → WithTop ℝ≥0 := fun w => J (-x,fun t => X t w)
  have hTm : Measurable T :=
    hJ.comp (measurable_const.prodMk (measurable_pi_lambda _ hM))
  have hEq : T =ᵐ[P] fun w => hitNegative X x w := by
    filter_upwards [hExact P F X hX hF hFC hRc (-x)] with w hw
    change T w = firstHittingTime X {-x} w at hw
    rw [hw]
    unfold firstHittingTime hitNegative
    apply congrArg sInf
    ext u
    simp only [mem_ofPred_eq,mem_image,mem_singleton_iff]
    constructor
    · rintro ⟨t,⟨ht,hx⟩,h⟩
      exact ⟨t,ht,h,hx⟩
    · rintro ⟨t,ht,h,hx⟩
      exact ⟨t,⟨ht,hx⟩,h⟩
  have hb (z : WithTop ℝ≥0) : 0 ≤ discountedAt p z ∧ discountedAt p z ≤ 1 := by
    cases z with
    | top => simp [discountedAt]
    | coe t =>
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) t.coe_nonneg)⟩
  have hI : Integrable (fun w => discountedAt p (T w)) P :=
    (integrable_const (1 : ℝ)).mono' ((discountMeas p).comp hTm).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb (T w)).1]
        exact (hb (T w)).2)
  exact hI.congr (hEq.mono fun w he => congrArg (discountedAt p) he)
