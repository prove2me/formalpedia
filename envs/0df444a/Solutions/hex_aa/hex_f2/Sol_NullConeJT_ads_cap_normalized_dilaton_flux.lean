-- Prove2me | solution 1 for NullConeJT.ads_cap_normalized_dilaton_flux
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:47:40.703484+00:00
-- url     : https://prove2.me/submissions/fb033419-e7b0-488b-8684-9551b9ed9b54

import Theorems.hex_e6.hex_53.Thm_NullConeJT_ads_null_dilaton_constraint
import Theorems.hex_bd.hex_86.Thm_NullConeJT_integrate_null_dilaton_flux
import Theorems.hex_e2.hex_bf.Thm_NullConeJT_ads_tip_affine_parameter
import Theorems.hex_80.hex_de.Thm_NullConeJT_ads_cap_clock_from_width
import Definitions.hex_24.hex_b0.Def_NullConeJTDilatonVariation
import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set NullConeJT
open scoped ContDiff

private theorem spatialDeriv {f : ℝ → Point} {v : Point} {u : ℝ}
    (h : HasDerivAt f v u) : HasDerivAt (fun t => (f t).2) v.2 u :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h

theorem solution (D : Set Point) (L ε w : ℝ) (spin : OneForm)
    (m : Fin 3 → Point → ℝ) (φ : Point → ℝ) (boundary : ℝ)
    (stationary : JTAdsNullStationary D L spin m φ boundary)
    (capPos : 0 < ε) (capInterior : ε < 1) (widthPos : 0 < w) :
    let angle := fun x : ℝ => Real.arctan (Real.sinh (x / (2 * L)))
    let σS := angle w
    let σc := angle (ε * w)
    let uc := tipAffine L σc
    let scale := deriv (distanceInAffine L (σc - σS)) uc
    let U := capClock L σc σS
    let ray := fun t =>
      let s := sigmaOfAffine L (uc + t / scale)
      (s - σS, s)
    (∀ t ∈ Icc 0 U, ray t ∈ closure D) →
    0 < U ∧ ray 0 = (σc - σS, σc) ∧ ray U = (0, σS) ∧
    (∀ t ∈ Ioo 0 U,
      HasDerivAt (deriv (m 2 ∘ ray)) (-((deriv (φ ∘ ray) t) ^ 2)) t) ∧
    (m 2 (ray U) - (m 2 (ray 0) + U * deriv (m 2 ∘ ray) 0) =
      -(∫ t in 0..U, (U - t) * (deriv (φ ∘ ray) t) ^ 2)) ∧
    m 2 (ray U) ≤ m 2 (ray 0) + U * deriv (m 2 ∘ ray) 0 := by
  let angle := fun x : ℝ => Real.arctan (Real.sinh (x / (2 * L)))
  let σS := angle w
  let σc := angle (ε * w)
  let uc := tipAffine L σc
  let scale := deriv (distanceInAffine L (σc - σS)) uc
  let U := capClock L σc σS
  let reset := fun t : ℝ => uc + t / scale
  let position := fun t => sigmaOfAffine L (reset t)
  let ray := fun t => (position t - σS, position t)
  change (∀ t ∈ Icc 0 U, ray t ∈ closure D) → _
  intro onRay
  have capFacts := NullConeJT.ads_cap_clock_from_width L ε stationary.radius capPos capInterior
  have capInside : 0 < σc ∧ σc < σS ∧ σS < Real.pi / 2 :=
    ⟨(capFacts.1 w widthPos).1, (capFacts.1 w widthPos).2.1, (capFacts.1 w widthPos).2.2.1⟩
  have scalePos : 0 < scale := (capFacts.2.2.1 w).1
  have cornerPos : 0 < σS := capInside.1.trans capInside.2.1
  have capStrip : |σc| < Real.pi / 2 := by
    rw [abs_of_pos capInside.1]
    exact capInside.2.1.trans capInside.2.2
  have cornerStrip : |σS| < Real.pi / 2 := by
    rw [abs_of_pos cornerPos]
    exact capInside.2.2
  have positiveClock : 0 < U := by
    have h := capFacts.2.2.2.1 (show (0 : ℝ) ∈ Ici 0 by simp) widthPos.le widthPos
    rw [capFacts.2.2.2.2] at h
    exact h
  have tip := NullConeJT.ads_tip_affine_parameter L σS stationary.radius cornerPos capInside.2.2
  have capReset : reset 0 = uc := by simp [reset]
  have cornerReset : reset U = tipAffine L σS := by
    change uc + (scale * (tipAffine L σS - uc)) / scale = tipAffine L σS
    rw [mul_div_cancel_left₀ _ scalePos.ne']
    ring
  have atCap : ray 0 = (σc - σS, σc) := by
    change (sigmaOfAffine L (reset 0) - σS, sigmaOfAffine L (reset 0)) = _
    rw [capReset, (tip.1 (σc - σS) σc capStrip).1]
  have atCorner : ray U = (0, σS) := by
    change (sigmaOfAffine L (reset U) - σS, sigmaOfAffine L (reset U)) = _
    rw [cornerReset, (tip.1 0 σS cornerStrip).1, sub_self]

  let V := fun u : ℝ => L / (L ^ 2 + u ^ 2)
  let v := fun t => V (reset t) / scale
  have resetDerivative (t) : HasDerivAt reset scale⁻¹ t := by
    simpa [reset] using (((hasDerivAt_id t).div_const scale).const_add uc)
  have positionDerivative (t) : HasDerivAt position (v t) t := by
    have dsigma : HasDerivAt (sigmaOfAffine L) (V (reset t)) (reset t) :=
      spatialDeriv (tip.2.2.2 (reset t)).1
    simpa [position, v, Function.comp_def, div_eq_mul_inv] using dsigma.comp t (resetDerivative t)
  have rayDerivative (t) : HasDerivAt ray (v t, v t) t :=
    ((positionDerivative t).sub_const σS).prodMk (positionDerivative t)
  have velocityDerivative (t) :
      HasDerivAt v (-2 * Real.tan (position t) * (v t) ^ 2) t := by
    have dV : HasDerivAt V (-(2 * L * reset t) / (L ^ 2 + (reset t) ^ 2) ^ 2) (reset t) :=
      spatialDeriv (tip.2.2.2 (reset t)).2.1
    have h := (dV.comp t (resetDerivative t)).div_const scale
    refine h.congr_deriv ?_
    dsimp [position, v, V, sigmaOfAffine]
    rw [Real.tan_arctan]
    have nonzero : L ^ 2 + (reset t) ^ 2 ≠ 0 := by have := stationary.radius; positivity
    field_simp [stationary.radius.ne', scalePos.ne', nonzero]

  have chain {f : Point → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
      HasDerivAt (f ∘ ray) (rightDerivative f (ray t) * v t) t := by
    refine ((hf (ray t)).hasFDerivAt.comp_hasDerivAt t (rayDerivative t)).congr_deriv ?_
    change fderiv ℝ f (ray t) (v t, v t) = _
    rw [show (v t, v t) = v t • ((1, 1) : Point) by simp, map_smul]
    simp [rightDerivative, smul_eq_mul, mul_comm]
  let Φ := m 2 ∘ ray
  let matter := φ ∘ ray
  let slope := fun t => rightDerivative (m 2) (ray t) * v t
  let matterSlope := fun t => rightDerivative φ (ray t) * v t
  have dΦ (t) : HasDerivAt Φ (slope t) t :=
    chain (stationary.dilatonRegular.differentiable (by norm_num)) t
  have dMatter (t) : HasDerivAt matter (matterSlope t) t :=
    chain (stationary.matterRegular.differentiable one_ne_zero) t
  have derivativeΦ : deriv Φ = slope := funext fun t => (dΦ t).deriv
  have derivativeMatter : deriv matter = matterSlope := funext fun t => (dMatter t).deriv
  have dΦRegular : ContDiff ℝ 1 (rightDerivative (m 2)) :=
    (stationary.dilatonRegular.fderiv_right (by norm_num)).clm_apply contDiff_const
  have cRay : Continuous ray := continuous_iff_continuousAt.mpr fun t => (rayDerivative t).continuousAt
  have cVel : Continuous v := continuous_iff_continuousAt.mpr fun t => (velocityDerivative t).continuousAt
  have cSlope : Continuous slope := (dΦRegular.continuous.comp cRay).mul cVel
  have cMatterSlope : Continuous matterSlope :=
    (((stationary.matterRegular.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp cRay).mul cVel
  have ODE (t : ℝ) (ht : t ∈ Ioo 0 U) : HasDerivAt slope (-((matterSlope t) ^ 2)) t := by
    have hclosure : ray t ∈ closure D := onRay t ⟨ht.1.le, ht.2.le⟩
    have hstrip : |(ray t).2| < Real.pi / 2 := (tip.2.1 0 (reset t)).1
    have equation := NullConeJT.ads_null_dilaton_constraint D L spin m φ boundary stationary
      (ray t) hclosure hstrip
    have h := (chain (dΦRegular.differentiable one_ne_zero) t).mul (velocityDerivative t)
    refine h.congr_deriv ?_
    change rightDerivative (rightDerivative (m 2)) (ray t) * v t * v t +
      rightDerivative (m 2) (ray t) * (-2 * Real.tan (position t) * v t ^ 2) =
        -((rightDerivative φ (ray t) * v t) ^ 2)
    change rightDerivative (rightDerivative (m 2)) (ray t) -
      2 * Real.tan (position t) * rightDerivative (m 2) (ray t) =
        -((rightDerivative φ (ray t)) ^ 2) at equation
    linear_combination (v t) ^ 2 * equation
  have integrated := NullConeJT.integrate_null_dilaton_flux U positiveClock.le Φ slope matterSlope
    (fun t _ => dΦ t) cSlope.continuousOn cMatterSlope.continuousOn ODE
  refine ⟨positiveClock, atCap, atCorner, ?_, ?_⟩
  · intro t ht
    change HasDerivAt (deriv Φ) (-((deriv matter t) ^ 2)) t
    rw [derivativeΦ, derivativeMatter]
    exact ODE t ht
  · change (Φ U - (Φ 0 + U * deriv Φ 0) =
        -(∫ t in 0..U, (U - t) * (deriv matter t) ^ 2)) ∧
      Φ U ≤ Φ 0 + U * deriv Φ 0
    rw [derivativeΦ, derivativeMatter]
    exact integrated
