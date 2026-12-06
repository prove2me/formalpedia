-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_4_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T01:52:07.938833+00:00
-- url     : https://prove2.me/submissions/3671cee8-65f0-424e-9eb9-51bef310e8f9

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_8c.hex_28.Thm_Kyprianou_Ch09_stageC_result_9_2_v2
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_4f.hex_42.Thm_Kyprianou_Ch09_McKean_mckeanKilledInfimumAtomRegularityByRectangles
import Theorems.hex_ea.hex_a7.Thm_Kyprianou_Ch09_McKean_unitWeightHingeProperties
import Theorems.hex_e7.hex_1a.Thm_Kyprianou_Ch09_McKean_unitWeightHingeRightDerivative
import Theorems.hex_f6.hex_9f.Thm_Kyprianou_Ch09_McKean_logCoordinatesOfUnitWeightHinge
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e) :
    let m := killedInfimumMoment P ν X e
    let z := Real.log (K*m)
    let v := fun x : ℝ => optionValue P F X (putGain K) q x (fun _ => 0)
    0 < m ∧ ConvexOn ℝ (Set.Ioi 0) (fun y => v (Real.log y)) ∧ ContinuousAt v z ∧
      DifferentiableWithinAt ℝ v (Set.Ici z) z ∧
      derivWithin v (Set.Ici z) z =
        -Real.exp z + K * ((P.prod ν) {p : Ω × E | pathInfAt X (e p.2) p.1 = 0}).toReal ∧
      (SmoothFitAt v z ↔ RegularBelow P X) := by
  intro m z v
  let μ := P.prod ν
  let I := fun p : Ω × E => pathInfAt X (e p.2) p.1
  let A := fun p : Ω × E => Real.exp (I p)
  let H := fun y : ℝ => ∫ p, max (1 - y*A p) 0 ∂μ
  let p0 := (μ {p | A p = 1}).toReal
  obtain ⟨hI,hI0⟩ := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum
    P ν F X e q K hX hClock hK hDomain
  have hA : AEMeasurable A μ := Real.measurable_exp.comp_aemeasurable hI
  have hR : ∀ᵐ p ∂μ, 0 < A p ∧ A p ≤ 1 := by
    filter_upwards [hI0] with p hp
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hp⟩
  obtain ⟨hm,_,hConv,hLip,hAff,_⟩ :=
    Kyprianou.Ch09.McKean.unitWeightHingeProperties μ A hA hR
  have hRight : HasDerivWithinAt H (-m+p0) (Ici 1) 1 :=
    Kyprianou.Ch09.McKean.unitWeightHingeRightDerivative μ A hA
      (hR.mono fun _ h => ⟨h.1.le,h.2⟩)
  obtain ⟨hCv,hC,hL,hD,_,_,_⟩ :=
    Kyprianou.Ch09.McKean.logCoordinatesOfUnitWeightHinge H m K p0 hm hK
      hConv hLip.continuous hAff hRight
  have h92 := Kyprianou.Ch09.stageC_result_9_2_v2 P ν F X e q K hX hClock hK hDomain
  have hNorm (x : ℝ) : mckeanPutFormula P ν X e K x = K*H (Real.exp x/(K*m)) := by
    have hkm : 0 < K*m := mul_pos hK hm
    have hEq (p : Ω × E) : max (K*m-Real.exp (x+I p)) 0 =
        (K*m)*max (1-(Real.exp x/(K*m))*A p) 0 := by
      rw [mul_max_of_nonneg _ _ hkm.le,mul_zero,Real.exp_add]
      congr 1
      change K*m-Real.exp x*A p = _
      rw [mul_sub,mul_one, ← mul_assoc (K*m), mul_comm (K*m),
        div_mul_cancel₀ _ hkm.ne']
    change (∫ p, max (K*m-Real.exp (x+I p)) 0 ∂μ) / m = _
    simp_rw [hEq, integral_const_mul]
    change K*m * H (Real.exp x/(K*m)) / m = _
    have hm0 : m ≠ 0 := hm.ne'
    exact (div_eq_iff hm0).mpr (by ring)
  have hv : v = fun x => K*H (Real.exp x/(K*m)) := by
    funext x
    exact (h92.2.2 x).2.1.trans (hNorm x)
  have hp : {p : Ω × E | A p = 1} = {p : Ω × E | I p = 0} := by
    ext p
    constructor
    · intro h
      exact Real.exp_injective (h.trans Real.exp_zero.symm)
    · intro h
      simpa [A,h] using Real.exp_zero
  have hStop : AdmissibleStop F (firstStrictBelow X 0) := by
    have hτ : AdmissibleStop F (firstStrictBelow (fun t w => z + X t w) z) := (h92.2.2 z).1
    have hEq : firstStrictBelow (fun t w => z + X t w) z = firstStrictBelow X 0 := by
      funext w
      unfold firstStrictBelow
      congr 1
      ext t
      constructor
      · rintro ⟨s,hs,hxs,rfl⟩
        exact ⟨s,hs,by linarith,rfl⟩
      · rintro ⟨s,hs,hxs,rfl⟩
        exact ⟨s,hs,by linarith,rfl⟩
    rw [← hEq]
    exact hτ
  have hAtom : p0 = 0 ↔ RegularBelow P X := by
    unfold p0
    rw [hp, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)]
    exact Kyprianou.Ch09.McKean.mckeanKilledInfimumAtomRegularityByRectangles P ν F X e q hX hClock hDomain hStop
  rw [hv]
  have hL0 := hL.derivWithin (uniqueDiffOn_Iic z z self_mem_Iic)
  have hD0 := hD.derivWithin (uniqueDiffOn_Ici z z self_mem_Ici)
  refine ⟨hm,hCv,hC.continuousAt,hD.differentiableWithinAt,?_,?_⟩
  · rw [hD0]
    simp only [p0,hp]
    rfl
  · unfold SmoothFitAt
    rw [hL0,hD0, ← hAtom]
    constructor
    · rintro ⟨_,_,hEq⟩
      exact (mul_eq_zero.mp (show K*p0 = 0 by linarith)).resolve_left hK.ne'
    · intro h
      exact ⟨hL.differentiableWithinAt, hD.differentiableWithinAt, by rw [h,mul_zero,add_zero]⟩
