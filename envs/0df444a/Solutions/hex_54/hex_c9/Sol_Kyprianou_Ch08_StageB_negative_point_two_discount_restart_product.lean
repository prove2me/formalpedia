-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.negative_point_two_discount_restart_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:29:41.397605+00:00
-- url     : https://prove2.me/submissions/3939cb50-98c6-47b6-8dc6-f8241dcb20d5

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_46.hex_86.Thm_Kyprianou_Ch08_StageB_rawStrictUpcrossingClock
import Theorems.hex_1a.hex_16.Thm_Kyprianou_Ch08_StageB_discountedRestartProductReward
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

private theorem discountMeas_87 (p : ℝ) : Measurable (discountedAt p) := by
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

/-- Product-kernel evaluation of the two-discount hitting payoff. Calendar
    discount is p before ruin and p+u for the residual upper passage. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hJoint : Measurable (fun a : ℝ≥0 × Ω => X a.1 a.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (p u x c : ℝ) :
    let τ := tauMinus X (-x)
    let T := hitNegative X x
    let E : Set Ω := {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -x-X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w - X (r w) w
    Measurable τ →
    (∀ᵐ w ∂(P.restrict E), 0 ≤ Z w) →
    (Measure.map (fun w => ((r w,Z w),Y w)) (P.restrict E) =
      ((P.restrict E).map (fun w => (r w,Z w))).prod (P.map (fun w t => X t w))) →
    (∀ᵐ w ∂P, τ w ≠ ⊤ →
      T w = (r w : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => Y w t) (Z w) ()) →
    (∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt (p+u) (tauPlus X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) →
    (∫⁻ w, ENNReal.ofReal (hitTwoTimePayoff X p u x w) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Real.exp (-p * (r w : ℝ) + c * (X (r w) w + x))) ∂P := by
  classical
  intro τ T E r Z Y hτ hNeg hLaw hClock hPass
  let R : Ω → (ℝ≥0 → ℝ) := fun w t => X t w
  let ρ := P.map R
  have hEm : MeasurableSet E := (hτ (measurableSet_singleton ⊤)).compl
  have hr : Measurable r := hτ.untopD 0
  have hS : Measurable (fun w => X (r w) w) := hJoint.comp (hr.prodMk measurable_id)
  have hZ : Measurable Z := measurable_const.sub hS
  have hY : Measurable Y := measurable_pi_lambda _ fun t =>
    (hJoint.comp ((hr.add_const t).prodMk measurable_id)).sub hS
  have hR : Measurable R := measurable_pi_lambda _ fun t =>
    hJoint.comp (measurable_const.prodMk measurable_id)
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hR.aemeasurable
  obtain ⟨C,hC,hCeq⟩ := rawStrictUpcrossingClock
  let W : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-p * (s : ℝ)))
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-c*z))
  let K : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun a => ENNReal.ofReal (discountedAt (p+u) (C a))
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hK : Measurable K := ((discountMeas_87 (p+u)).comp hC).ennreal_ofReal
  have hP (z : ℝ) (hz : 0 ≤ z) : (∫⁻ y, K (z,y) ∂ρ) = g z := by
    have hM : Measurable (fun y : ℝ≥0 → ℝ => K (z,y)) :=
      hK.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ y, K (z,y) ∂P.map R) = _
    rw [lintegral_map hM hR]
    refine Eq.trans (lintegral_congr fun w => ?_) (hPass z hz)
    change ENNReal.ofReal (discountedAt (p+u) (C (z,R w))) =
      ENNReal.ofReal (discountedAt (p+u) (tauPlus X z w))
    rw [hCeq z (R w) (hRight w)]
    rfl
  have hUse := discountedRestartProductReward (P.restrict E) ρ r Z Y hr hZ hY
    hLaw hNeg W hW K hK g hg hP
  have hRet : (∫⁻ w, ENNReal.ofReal (hitTwoTimePayoff X p u x w) ∂P) =
      ∫⁻ w in E, W (r w) * K (Z w,Y w) ∂P := by
    rw [← lintegral_indicator hEm]
    apply lintegral_congr_ae
    filter_upwards [hClock] with w hw
    by_cases hf : τ w = ⊤
    · rw [Set.indicator_of_notMem (show w ∉ E from not_not.mpr hf)]
      change ENNReal.ofReal (match T w with
        | ⊤ => 0 | (t : ℝ≥0) => match τ w with
          | ⊤ => 0 | (s : ℝ≥0) => Real.exp (-p * (t : ℝ) - u * ((t : ℝ) - (s : ℝ)))) = 0
      rw [hf]
      cases T w <;> simp
    · rw [Set.indicator_of_mem (show w ∈ E from hf)]
      have hYR (t : ℝ≥0) : ContinuousWithinAt (Y w) (Ici t) t := by
        have hShift : ContinuousWithinAt (fun s => X (r w+s) w) (Ici t) t :=
          (hRight w (r w+t)).comp (continuous_const.add continuous_id).continuousWithinAt
            (fun a ha => (show r w+t ≤ r w+a from add_le_add_right (show t ≤ a from ha) _))
        exact hShift.sub continuousWithinAt_const
      have hCw : C (Z w,Y w) = tauPlus (fun t (_ : Unit) => Y w t) (Z w) () := hCeq _ _ hYR
      have hrs : τ w = (r w : WithTop ℝ≥0) := by
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hf
        change τ w = (((τ w).untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0)
        rw [← hs, WithTop.untopD_coe]
      change ENNReal.ofReal (match T w with
        | ⊤ => 0 | (t : ℝ≥0) => match τ w with
          | ⊤ => 0 | (s : ℝ≥0) => Real.exp (-p * (t : ℝ) - u * ((t : ℝ) - (s : ℝ)))) =
        W (r w) * ENNReal.ofReal (discountedAt (p+u) (C (Z w,Y w)))
      rw [hw hf, hrs, ← hCw]
      cases hD : C (Z w,Y w) with
      | top => rw [WithTop.add_top]; simp [discountedAt]
      | coe a =>
        rw [← WithTop.coe_add]
        change ENNReal.ofReal (Real.exp (-p * ((r w+a : ℝ≥0) : ℝ) - u * (((r w+a : ℝ≥0) : ℝ) - (r w : ℝ)))) =
          ENNReal.ofReal (Real.exp (-p * (r w : ℝ))) * ENNReal.ofReal (Real.exp (-(p+u) * (a : ℝ)))
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        push_cast
        ring
  rw [hRet,hUse]
  apply lintegral_congr
  intro w
  dsimp [W,g,Z]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring
