-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scaleDerivativeTailFormula
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:06.717089+00:00
-- url     : https://prove2.me/submissions/117f313a-ab8e-4224-9518-590eb524ddeb

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
import Theorems.hex_62.hex_af.Thm_RefractedLevy2010_Bridges_scaleDerivativePrimitiveExact
import Theorems.hex_18.hex_02.Thm_RefractedLevy2010_Bridges_positivePrimitiveLaplaceDerivative
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (b r : ℝ) (hb : 0 ≤ b) (hr : 0 < r)
    (hI : IntegrableOn (fun s => Real.exp (-r*s)*W s) (Ioi b)) :
    IntegrableOn (fun s => Real.exp (-r*s)*deriv W s) (Ioi b) ∧
      tailLaplace (deriv W) r b = r*tailLaplace W r b-Real.exp (-r*b)*W b := by
  let F (s : ℝ) := W (b+s)
  let D (s : ℝ) := deriv W (b+s)
  have hWmon : Monotone W := by
    intro x y hxy
    by_cases hy : y < 0
    · rw [hW.1 x (hxy.trans_lt hy),hW.1 y hy]
    by_cases hx : x < 0
    · rw [hW.1 x hx]
      exact hW.2.1 y (le_of_not_gt hy)
    exact hW.2.2.2.1 (mem_Ici.mpr (le_of_not_gt hx)) (mem_Ici.mpr (le_of_not_gt hy)) hxy
  have hDL (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn D (Ioc 0 s) ∧ (∫ u in Ioc (0 : ℝ) s, D u) = F s-W b :=
    Bridges.scaleDerivativePrimitiveExact X hX q hq W hW b s hb hs
  obtain ⟨hFI,hFT⟩ := Bridges.translateTailLaplace W r b 0 (by simpa only [add_zero] using hI)
  let e (s : ℝ) := Real.exp (-(r*s))
  have hFI' : IntegrableOn (fun s => e s * F s) (Ioi 0) := by simpa only [e,neg_mul,F] using hFI
  obtain ⟨hE,hEt⟩ := positive_laplace_constant_reference r hr
  have hC : IntegrableOn (fun s => e s*(F s-W b)) (Ioi 0) := by
    simp only [mul_sub]
    exact hFI'.sub (hE.mul_const _)
  have hDL := Bridges.positivePrimitiveLaplaceDerivative D (fun s => F s-W b) r hr
    (fun _ => hWmon.deriv_nonneg) hDL hC
  let f (s : ℝ) := b+s
  let N (s : ℝ) := Real.exp (-r*s)*deriv W s
  have hmp : MeasurePreserving f volume volume := measurePreserving_add_left volume b
  have hme : MeasurableEmbedding f := (Homeomorph.addLeft b).measurableEmbedding
  have hS : f ⁻¹' Ioi b = Ioi 0 := by ext s; simp [f]
  have hN : IntegrableOn N (Ioi b) := by
    apply (hmp.integrableOn_comp_preimage hme (s := Ioi b)).1
    rw [hS]
    refine (hDL.1.const_mul (Real.exp (-r*b))).congr (Eventually.of_forall fun s => ?_)
    change Real.exp (-r*b) * (Real.exp (-(r*s))*deriv W (b+s)) =
      Real.exp (-r*(b+s))*deriv W (b+s)
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  obtain ⟨_,hDT⟩ := Bridges.translateTailLaplace (deriv W) r b 0
    (by simpa only [add_zero] using hN)
  have hIeq :
      (∫ s in Ioi (0 : ℝ), e s*(F s-W b)) = tailLaplace F r 0 - W b/r := by
    simp only [mul_sub]
    rw [integral_sub hFI' (hE.mul_const _),integral_mul_const,hEt]
    change (∫ s in Ioi (0 : ℝ), e s*F s) - (1/r)*W b = _
    rw [mul_comm (1/r),one_div,← div_eq_mul_inv]
    simp only [tailLaplace,e,neg_mul]
  change tailLaplace D r 0 = _ at hDT
  simp only [add_zero] at hDT hFT
  have hEq : tailLaplace D r 0 = r*(tailLaplace F r 0-W b/r) := by
    have H := hDL.2
    change (∫ s in Ioi (0 : ℝ), e s*D s) =
      r*(∫ s in Ioi (0 : ℝ), e s*(F s-W b)) at H
    rw [hIeq] at H
    simpa only [tailLaplace,e,neg_mul] using H
  rw [hDT,hFT] at hEq
  refine ⟨hN,?_⟩
  have hx := congrArg (fun z : ℝ => Real.exp (-r*b)*z) hEq
  have hExp : Real.exp (-r*b)*Real.exp (r*b) = 1 := by rw [← Real.exp_add]; simp [neg_mul]
  have hx' : tailLaplace (deriv W) r b =
    Real.exp (-r*b) * (r*(Real.exp (r*b)*tailLaplace W r b-W b/r)) := by
    simpa only [← mul_assoc,hExp,one_mul] using hx
  rw [hx',mul_sub,mul_sub]
  calc
    _ = r*((Real.exp (-r*b)*Real.exp (r*b))*tailLaplace W r b) -
      Real.exp (-r*b)*(r*(W b/r)) := by ring
    _ = _ := by rw [hExp,one_mul,show r*(W b/r) = W b by field_simp [hr.ne']]
