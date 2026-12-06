-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceBVExponentStrictlyExceedsMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T02:50:59.063866+00:00
-- url     : https://prove2.me/submissions/36d7d8b0-3e35-4f12-893e-16e11ee8b2f0

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_f7.hex_d4.Thm_Kyprianou_Ch09_Games_nonconstantOfSublinearLaplaceLossV1
import Theorems.hex_9c.hex_a2.Thm_Kyprianou_Ch09_Games_strictExpJensenV1
import Theorems.hex_fe.hex_72.Thm_Kyprianou_Ch09_bvSubordinatorLossFromActualExponentV1
import Theorems.hex_ab.hex_b7.Thm_Kyprianou_Ch09_strictJumpLaplaceLossDoubleV1

open MeasureTheory Filter Set
open scoped NNReal
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
set_option autoImplicit false

/-- In the bounded-variation model, strictly sublinear jump loss makes
the unit Laplace exponent strictly greater than the process mean. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (jumpMeasure : Measure ℝ) (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hMean : Integrable (S 1) P) (hMeanP : 0 < ∫ w, S 1 w ∂P) :
    d - (∫ w, S 1 w ∂P) < ψ 1 := by
  obtain ⟨_,hJ1,hLaw⟩ := Kyprianou.Ch09.bvSubordinatorLossFromActualExponentV1
    P X ψ d S jumpMeasure hBV hMean hMeanP
  rcases hBV with ⟨hd,_,hψ,hSplit,_,_⟩
  let J := fun θ : ℝ => ∫ y in Ioi (0:ℝ), (1 - Real.exp (-θ*y)) ∂jumpMeasure
  have hS : X 1 =ᵐ[P] fun w => d - S 1 w :=
    hSplit.mono fun w hw => by simpa using hw 1
  have hi : Integrable (X 1) P :=
    ((integrable_const (μ := P) d).sub hMean).congr hS.symm
  have h₁ : (∫ w, Real.exp (-S 1 w) ∂P) = Real.exp (-(J 1)) := by
    simpa only [J, one_mul, NNReal.coe_one, neg_one_mul, neg_mul] using (hLaw 1 zero_le_one 1).2
  have h₂ : (∫ w, Real.exp (-(2:ℝ)*S 1 w) ∂P) = Real.exp (-(J 2)) := by
    simpa only [J, one_mul, NNReal.coe_one, neg_one_mul, neg_mul] using (hLaw 2 (by norm_num) 1).2
  have hLoss : J 2 < 2 * J 1 := by
    have h' : 0 < ∫ y in Ioi (0:ℝ), 1 - Real.exp (-y) ∂jumpMeasure := by
      simpa only [J, neg_one_mul] using hJ1
    simpa only [J, one_mul, neg_one_mul, neg_mul] using
      Kyprianou.Ch09.strictJumpLaplaceLossDoubleV1 jumpMeasure h'
  have hNC := nonconstantOfSublinearLaplaceLossV1 P (S 1) (J 1) (J 2) h₁ h₂ hLoss
  have hXC : ¬ (X 1 =ᵐ[P] fun _ => ∫ w, X 1 w ∂P) := by
    intro h
    apply hNC (d - (∫ w, X 1 w ∂P))
    filter_upwards [hS,h] with w hw h
    change S 1 w = d - (∫ w, X 1 w ∂P)
    change X 1 w = ∫ w, X 1 w ∂P at h
    linarith
  have hExp : Integrable (fun w => Real.exp (X 1 w)) P ∧
      (∫ w, Real.exp (X 1 w) ∂P) = Real.exp (ψ 1) := by
    simpa only [one_mul, NNReal.coe_one] using hψ 1 zero_le_one 1
  have hj := strictExpJensenV1 P (X 1) hi hExp.1 hXC
  rw [hExp.2, Real.exp_lt_exp, integral_congr_ae hS,
    integral_sub (integrable_const d) hMean] at hj
  simpa [measureReal_def] using hj
