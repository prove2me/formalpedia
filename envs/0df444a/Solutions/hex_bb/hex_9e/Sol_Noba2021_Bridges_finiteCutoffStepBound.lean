-- Prove2me | solution 1 for Noba2021.Bridges.finiteCutoffStepBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:35:08.199477+00:00
-- url     : https://prove2.me/submissions/63a31926-bb6a-4f5a-91fe-88fb5413b808

import Theorems.hex_14.hex_31.Thm_Noba2021_Bridges_gaussianAffineLipschitzStep
import Theorems.hex_e6.hex_87.Thm_Noba2021_Bridges_finiteJumpTimeLipschitzStep
import Theorems.hex_1b.hex_9b.Thm_Noba2021_Bridges_finiteJumpGaussianStepCombination
import Theorems.hex_c3.hex_94.Thm_Noba2021_Bridges_finiteJumpGeneratorLipschitz
import Theorems.hex_f9.hex_8c.Thm_Noba2021_Bridges_convolutionLipschitzFirstMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν J : Measure ℝ) [IsFiniteMeasure ν] [IsProbabilityMeasure J]
    (hν : Integrable (fun z : ℝ => z) ν) (t v : ℝ≥0)
    (hJ : ∀ ξ : ℝ, charFun J ξ =
      Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν)))
    (b C E : ℝ) (hC : 0≤C) (hE : 0≤E) (w d e : ℝ → ℝ)
    (L : ℝ≥0) (hw : LipschitzWith L w) (he : ∀ x, |e x|≤E)
    (hT : ∀ x y, |w (x+y)-w x-d x*y-e x/2*y^2|≤C*|y|^3) :
    let G := gaussianReal (b*(t:ℝ)) (t*v)
    let T := (t:ℝ)
    let N := gaussianReal 0 v
    let B (x : ℝ) := ∫ z, w (x+z)-w x ∂ν
    let g (x : ℝ) := b*d x+e x/2*(v:ℝ)+B x
    let R₁ := E/2*(b*T)^2+4*C*(|b*T|^3+(Real.sqrt T)^3*(∫ z, |z|^3 ∂N))
    let R₂ := 2*(L:ℝ)*(ν univ).toReal*(∫ z, |z| ∂ν)*T^2
    let R₃ := T*2*(L:ℝ)*(ν univ).toReal*(|b*T|+(Real.sqrt T)*(∫ z, |z| ∂N))
    Integrable (fun z : ℝ => z) (G∗J) ∧
      ∀ x, |(∫ z, w (x+z) ∂(G∗J))-w x-T*g x|≤R₁+R₂+R₃ := by
  dsimp only
  let G := gaussianReal (b*(t:ℝ)) (t*v)
  let T := (t:ℝ)
  let N := gaussianReal 0 v
  let B (x : ℝ) := ∫ z, w (x+z)-w x ∂ν
  let g (x : ℝ) := b*d x+e x/2*(v:ℝ)
  let R₁ := E/2*(b*T)^2+4*C*(|b*T|^3+(Real.sqrt T)^3*(∫ z, |z|^3 ∂N))
  let R₂ := 2*(L:ℝ)*(ν univ).toReal*(∫ z, |z| ∂ν)*T^2
  let R₃ := T*2*(L:ℝ)*(ν univ).toReal*(|b*T|+(Real.sqrt T)*(∫ z, |z| ∂N))
  let m := (2:ℝ≥0)*L*(ν univ).toNNReal
  have H := Noba2021.Bridges.gaussianAffineLipschitzStep v b C E hC hE w d e L hw he hT t
  have hj : Integrable (fun z : ℝ => z) J := by
    have H := Noba2021.Bridges.finiteJumpTimeLipschitzStep ν J hν t hJ id 1 LipschitzWith.id 0
    simpa only [id_eq,zero_add] using H.1
  obtain ⟨_,hGJ,hF⟩ := Noba2021.Bridges.convolutionLipschitzFirstMoment G J H.1 hj w L hw
  have hB : LipschitzWith m B :=
    (Noba2021.Bridges.finiteJumpGeneratorLipschitz ν hν w L hw).2
  have h1 : 0≤R₁ := by
    unfold R₁
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (by positivity) (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity)))))
  have h2 : 0≤R₂ := by
    unfold R₂
    exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _))) (sq_nonneg _)
  have hc := Noba2021.Bridges.finiteJumpGaussianStepCombination G J w g B T R₂ R₁
    t.coe_nonneg h2 h1 m hB H.1 (fun x => (H.2.2 x).1) (fun x => (hF x).1)
    (fun x => (H.2.2 x).2)
    (fun x => (Noba2021.Bridges.finiteJumpTimeLipschitzStep ν J hν t hJ w L hw x).2)
  refine ⟨hGJ,fun x => ?_⟩
  change |(∫ z, w (x+z) ∂(G∗J))-w x-T*(g x+B x)|≤R₁+R₂+R₃
  rw [(hF x).2]
  refine (hc x).trans ?_
  have hM : (m:ℝ)=2*(L:ℝ)*(ν univ).toReal := by rfl
  rw [hM]
  unfold R₃
  have H' := mul_le_mul_of_nonneg_left H.2.1
    (show 0≤T*2*(L:ℝ)*(ν univ).toReal by positivity)
  linarith
