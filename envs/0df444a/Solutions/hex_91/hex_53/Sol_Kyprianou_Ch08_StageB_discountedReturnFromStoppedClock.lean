-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedReturnFromStoppedClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:51.07463+00:00
-- url     : https://prove2.me/submissions/110d73c8-ed76-4f05-8f89-9515717906fd

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_46.hex_86.Thm_Kyprianou_Ch08_StageB_rawStrictUpcrossingClock
import Theorems.hex_1a.hex_16.Thm_Kyprianou_Ch08_StageB_discountedRestartProductReward
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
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

private theorem discountAdd (p : ℝ) (s : ℝ≥0) (t : WithTop ℝ≥0) :
    ENNReal.ofReal (discountedAt p ((s : WithTop ℝ≥0) + t)) =
      ENNReal.ofReal (Real.exp (-p * (s : ℝ))) * ENNReal.ofReal (discountedAt p t) := by
  cases t with
  | top =>
      rw [WithTop.add_top]
      simp [discountedAt]
  | coe u =>
      rw [← WithTop.coe_add]
      change ENNReal.ofReal (Real.exp (-p * ((s : ℝ) + (u : ℝ)))) =
        ENNReal.ofReal (Real.exp (-p * (s : ℝ))) * ENNReal.ofReal (Real.exp (-p * (u : ℝ)))
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- The discounted actual point-return clock, on the exact stopped
    clock/future path factorization, equals the exponential ruin-deficit
    reward after conditioning on the finite ruin time and deficit. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (p c : ℝ) (τ T : Ω → WithTop ℝ≥0) (hτ : Measurable τ) :
    let E : Set Ω := {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w - X (r w) w
    (∀ᵐ w ∂(P.restrict E), 0 ≤ Z w) →
    (Measure.map (fun w => ((r w,Z w),Y w)) (P.restrict E) =
      ((P.restrict E).map (fun w => (r w,Z w))).prod (P.map (fun w t => X t w))) →
    (∀ᵐ w ∂P, τ w = ⊤ → T w = ⊤) →
    (∀ᵐ w ∂P, τ w ≠ ⊤ →
      T w = (r w : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => Y w t) (Z w) ()) →
    (∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt p (tauPlus X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) →
    (∫⁻ w, ENNReal.ofReal (discountedAt p (T w)) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Real.exp (-p * (r w : ℝ) + c * X (r w) w)) ∂P := by
  classical
  intro E r Z Y hNeg hLaw hInf hClock hPass
  let R : Ω → (ℝ≥0 → ℝ) := fun w t => X t w
  let ρ := P.map R
  have hEm : MeasurableSet E := (hτ (measurableSet_singleton ⊤)).compl
  have hr : Measurable r := hτ.untopD 0
  have hS : Measurable (fun w => X (r w) w) := hJoint.comp (hr.prodMk measurable_id)
  have hZ : Measurable Z := hS.neg
  have hY : Measurable Y := measurable_pi_lambda _ fun t =>
    (hJoint.comp ((hr.add_const t).prodMk measurable_id)).sub hS
  have hR : Measurable R := measurable_pi_lambda _ fun t =>
    hJoint.comp (measurable_const.prodMk measurable_id)
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hR.aemeasurable
  obtain ⟨C,hC,hCeq⟩ := rawStrictUpcrossingClock
  let W : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-p * (s : ℝ)))
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-c*z))
  let K : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun a => ENNReal.ofReal (discountedAt p (C a))
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hK : Measurable K := ((discountMeas p).comp hC).ennreal_ofReal
  have hP (z : ℝ) (hz : 0 ≤ z) : (∫⁻ y, K (z,y) ∂ρ) = g z := by
    have hM : Measurable (fun y : ℝ≥0 → ℝ => K (z,y)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ y, K (z,y) ∂P.map R) = _
    rw [lintegral_map hM hR]
    refine Eq.trans (lintegral_congr fun w => ?_) (hPass z hz)
    change ENNReal.ofReal (discountedAt p (C (z,R w))) =
      ENNReal.ofReal (discountedAt p (tauPlus X z w))
    rw [hCeq z (R w) (hRight w)]
    rfl
  have hUse := discountedRestartProductReward (P.restrict E) ρ r Z Y hr hZ hY
    hLaw hNeg W hW K hK g hg hP
  have hRet : (∫⁻ w, ENNReal.ofReal (discountedAt p (T w)) ∂P) =
      ∫⁻ w in E, W (r w) * K (Z w,Y w) ∂P := by
    rw [← lintegral_indicator hEm]
    apply lintegral_congr_ae
    filter_upwards [hClock,hInf] with w hw hwi
    by_cases hf : τ w = ⊤
    · rw [hwi hf, Set.indicator_of_notMem (show w ∉ E from not_not.mpr hf)]
      simp [discountedAt]
    · rw [hw hf, Set.indicator_of_mem (show w ∈ E from hf), discountAdd]
      have hYR (t : ℝ≥0) : ContinuousWithinAt (Y w) (Ici t) t := by
        have hShift : ContinuousWithinAt (fun s => X (r w+s) w) (Ici t) t :=
          (hRight w (r w+t)).comp (continuous_const.add continuous_id).continuousWithinAt
            (fun a ha => (show r w+t ≤ r w+a from add_le_add_right (show t ≤ a from ha) _))
        exact hShift.sub continuousWithinAt_const
      dsimp only [W,K]
      rw [show C (Z w,Y w) = tauPlus (fun t (_ : Unit) => Y w t) (Z w) () from hCeq _ _ hYR]
  rw [hRet,hUse]
  apply lintegral_congr
  intro w
  dsimp [W,g,Z]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  rw [show -c * -X (r w) w = c * X (r w) w by ring]
