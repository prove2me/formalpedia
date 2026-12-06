-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.appellCandidateFit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:23:11.674837+00:00
-- url     : https://prove2.me/submissions/f747f0e7-47c9-43a5-9790-ea94169c0d5d

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_8f.hex_1e.Thm_Kyprianou_Ch09_AppellLane_leftCutDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped Topology ENNReal

/-- The derivative at the left of the cutoff for a truncated polynomial average.
Compactness bounds the secants even when the observation itself is unbounded. -/
private theorem polynomialLeftCutDerivative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → ℝ)
    (hY : AEMeasurable Y P) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (Q : Polynomial ℝ) (z : ℝ) (hz : Q.eval z = 0) :
    HasDerivWithinAt (fun x => ∫ w, if x + Y w < z then Q.eval (x + Y w) else 0 ∂P)
      (Q.derivative.eval z * (P {w | Y w = 0}).toReal) (Iic z) z := by
  have hzI : z ∈ Icc (z - 1) z := ⟨sub_le_self _ zero_le_one, le_rfl⟩
  have hcont : Continuous (fun u : ℝ => ‖Q.derivative.eval u‖) :=
    Q.derivative.continuous.norm
  obtain ⟨u,_,hu⟩ := (isCompact_Icc (a := z-1) (b := z)).exists_isMaxOn
    ⟨z,hzI⟩ hcont.continuousOn
  exact Kyprianou.Ch09.AppellLane.leftCutDerivative
    P Y hY hY0 Q.eval z (Q.derivative.eval z) ‖Q.derivative.eval u‖
    Q.continuous hz (Q.hasDerivAt z) (norm_nonneg _) (fun v hv => by
      simpa only [hz, sub_zero, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ => Q.hasDerivWithinAt x _) (fun x hx => hu hx) (convex_Icc _ _) hzI hv)

/-- A correction that vanishes above the threshold produces exactly the
difference of the two one-sided derivatives. -/
private theorem fitFromCutDerivative (v c : ℝ → ℝ) (z D : ℝ) (n : ℕ)
    (hleft : ∀ x ≤ z, v x = x ^ n - c x)
    (hright : ∀ x, z ≤ x → v x = x ^ n)
    (hcut : HasDerivWithinAt c D (Iic z) z) :
    DifferentiableWithinAt ℝ v (Iic z) z ∧
    DifferentiableWithinAt ℝ v (Ici z) z ∧
    derivWithin v (Iic z) z = derivWithin v (Ici z) z - D ∧
    (derivWithin v (Iic z) z = derivWithin v (Ici z) z ↔ D = 0) := by
  let d := (n : ℝ) * z ^ (n - 1)
  have hpow : HasDerivAt (fun x : ℝ => x ^ n) d z := by
    exact hasDerivAt_pow n z
  have hl : HasDerivWithinAt v (d - D) (Iic z) z :=
    ((hpow.hasDerivWithinAt (s := Iic z)).sub hcut).congr hleft (hleft z le_rfl)
  have hr : HasDerivWithinAt v d (Ici z) z :=
    (hpow.hasDerivWithinAt (s := Ici z)).congr hright (hright z le_rfl)
  have hdl := hl.derivWithin (uniqueDiffOn_Iic z z self_mem_Iic)
  have hdr := hr.derivWithin (uniqueDiffOn_Ici z z self_mem_Ici)
  refine ⟨hl.differentiableWithinAt, hr.differentiableWithinAt, ?_, ?_⟩
  · rw [hdl, hdr]
  · rw [hdl, hdr]
    constructor
    · intro h
      linarith
    · rintro rfl
      simp

/-- The derivative gap and smooth-fit test of the Appell candidate.
For fixed degree they depend on the atom at zero and the root derivative alone. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (Q : Polynomial ℝ) (z : ℝ) (n : ℕ) (hz : Q.eval z = 0)
    (hMean : ∀ x : ℝ, Integrable (fun w => Q.eval (x + Y w)) P ∧
        (∫ w, Q.eval (x + Y w) ∂P) = x ^ n) :
    let v := fun x => ∫ w, if z ≤ x + Y w then Q.eval (x + Y w) else 0 ∂P
    let D := Q.derivative.eval z * (P {w | Y w = 0}).toReal
    DifferentiableWithinAt ℝ v (Iic z) z ∧
    DifferentiableWithinAt ℝ v (Ici z) z ∧
    derivWithin v (Iic z) z = derivWithin v (Ici z) z - D ∧
    (SmoothFitAt v z ↔ D = 0) := by
  intro v D
  let c := fun x => ∫ w, if x + Y w < z then Q.eval (x + Y w) else 0 ∂P
  have hL (x : ℝ) : v x = x ^ n - c x := by
    let f := fun y : ℝ => Q.eval (x + y)
    let k := fun y : ℝ => if x + y < z then f y else 0
    have hkm : Measurable k :=
      (Q.continuous.measurable.comp (measurable_const.add measurable_id)).ite
        (measurableSet_lt (measurable_const.add measurable_id) measurable_const) measurable_const
    have hki : Integrable (fun w => k (Y w)) P :=
      (hMean x).1.mono (hkm.comp_aemeasurable hY).aestronglyMeasurable (by
        filter_upwards [] with w
        by_cases hw : x + Y w < z <;> simp [k,f,hw])
    change v x = x ^ n - ∫ w, k (Y w) ∂P
    rw [← (hMean x).2, ← integral_sub (hMean x).1 hki]
    apply integral_congr_ae
    filter_upwards [] with w
    change (if z ≤ x + Y w then f (Y w) else 0) = f (Y w) - k (Y w)
    by_cases hw : x + Y w < z
    · simp [k,hw,not_le.mpr hw]
    · simp [k,hw,le_of_not_gt hw]
  have hR (x : ℝ) (hx : z ≤ x) : v x = x ^ n := by
    rw [← (hMean x).2]
    apply integral_congr_ae
    filter_upwards [hY0] with w hw
    exact if_pos (hx.trans (le_add_of_nonneg_right hw))
  have hcut : HasDerivWithinAt c D (Iic z) z :=
    polynomialLeftCutDerivative P Y hY hY0 Q z hz
  obtain ⟨hl,hr,hd,heq⟩ := fitFromCutDerivative
    v c z D n (fun x _ => hL x) hR hcut
  exact ⟨hl,hr,hd,⟨fun h => heq.mp h.2.2, fun h => ⟨hl,hr,heq.mpr h⟩⟩⟩
