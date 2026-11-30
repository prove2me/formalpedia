-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledStoppedExponentialPayoffFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:10:57.023375+00:00
-- url     : https://prove2.me/submissions/03b4a544-b7be-415f-a785-36434b9aa612

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Theorems.hex_1b.hex_87.Thm_Kyprianou_Ch05_strictClockStoppedProductNonnegativeV1
import Theorems.hex_c0.hex_6a.Thm_Kyprianou_Ch05_pathClockStoppedMarkAEMeasurableV1
import Theorems.hex_3a.hex_ff.Thm_Kyprianou_Ch05_weightedStoppedProductLIntegralV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (Phi : ℝ → ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (x alpha beta : ℝ) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 ≤ x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : ∀ᵐ w ∂P, T (x,fun t => Y t w) ≠ ⊤) (s : NNReal) :
    let r := fun w => (T (x,fun t => Y t w)).toNNReal
    (∫⁻ w, ENNReal.ofReal (Real.exp (-(alpha+eta)*((r w+s : NNReal) : ℝ)
        - beta * Y (r w+s) w)) ∂P) =
    ENNReal.ofReal (Real.exp (-(s : ℝ)*(alpha+Phi beta))) *
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(alpha+eta)*(r w : ℝ)
        - beta * Y (r w) w)) ∂P  := by
  classical
  dsimp only
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  let r : Omega → NNReal := fun w => (T (x,W w)).toNNReal
  let I : Omega → NNReal × ℝ := fun w => (r w,Y (r w) w)
  let V : Omega → (NNReal → ℝ) := fun w u => Y (r w+u) w-Y (r w) w
  let A : NNReal × ℝ → ENNReal := fun a =>
    ENNReal.ofReal (Real.exp (-(alpha+eta)*(a.1 : ℝ)-beta*a.2))
  let B : (NNReal × ℝ) × (NNReal → ℝ) → ENNReal := fun p =>
    ENNReal.ofReal (Real.exp (-beta * p.2 s))
  let c := ENNReal.ofReal (Real.exp (-(alpha+eta)*(s : ℝ)))
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  haveI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW
  have hTm' : Measurable (fun f => T (x,f)) :=
    hTm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hI,hV⟩ := pathClockStoppedMarkAEMeasurableV1 P Y hKilled.1.1 _ hTm'
  have hMap := strictClockStoppedProductNonnegativeV1 P Y hKilled.1.1 hKilled.1.2
    x hx T hTm hT hfin
  have hA : Measurable A := by fun_prop
  have hB : Measurable B := by fun_prop
  have hE (a : NNReal × ℝ) : (∫⁻ b, B (a,b) ∂(P.map W)) =
      ENNReal.ofReal (Real.exp (-(s : ℝ)*(Phi beta-eta))) := by
    have hm : Measurable (fun f : NNReal → ℝ => ENNReal.ofReal (Real.exp (-beta*f s))) :=
      by fun_prop
    change (∫⁻ f, ENNReal.ofReal (Real.exp (-beta*f s)) ∂(P.map W)) = _
    rw [lintegral_map' hm.aemeasurable hW]
    have hnon : ∀ᵐ w ∂P, 0 ≤ Real.exp (-beta*Y s w) :=
      ae_of_all _ fun w => Real.exp_nonneg _
    have hme : AEStronglyMeasurable (fun w => Real.exp (-beta*Y s w)) P :=
      ((Real.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul (Kyprianou.Ch02.levyCoordinateAEMeasurableV1
          P Y hKilled.1.1 s)))).aestronglyMeasurable
    have hi : Integrable (fun w => Real.exp (-beta*Y s w)) P := by
      refine (integrable_const (1 : ℝ)).mono' hme ?_
      filter_upwards [hKilled.1.2] with w hm'
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
        (by rw [← congrFun hKilled.1.1.start_zero w]; exact hm' bot_le)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnon, hLaplaceLaw s beta hb]
  calc
    _ = c * ∫⁻ w, A (I w) * B (I w,V w) ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro w
      dsimp [c,A,B,I,V,r,W]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
      congr 2
      push_cast
      ring
    _ = c * (∫⁻ a, A a * (∫⁻ b, B (a,b) ∂(P.map W)) ∂(P.map I)) := by
      rw [weightedStoppedProductLIntegralV1 P I V (P.map W) hI hV hMap A B hA hB]
    _ = _ := by
      simp_rw [hE]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_map' hA.aemeasurable hI]
      rw [mul_comm _ (ENNReal.ofReal (Real.exp (-(s : ℝ)*(Phi beta-eta)))), ← mul_assoc]
      congr 1
      dsimp [c]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
