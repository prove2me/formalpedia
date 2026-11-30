-- Prove2me | solution 1 for FoundationsML.ModelSelection.exp_loss_psi_transform_excess_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:30.120682+00:00
-- url     : https://prove2.me/submissions/5c9b0af6-0e99-4cb5-ae59-2469d2ee831e

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_04.hex_ff.Thm_FoundationsML_ModelSelection_phi_zero_le_phi_loss_of_disagreement
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs

open MeasureTheory FoundationsML.ModelSelection

lemma psi_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun θ : ℝ => 1 - Real.sqrt (1 - θ ^ 2)) := by
  refine ⟨convex_Icc 0 1, fun a ha b hb s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have ha1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hb1 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  set p := Real.sqrt (1 - a ^ 2)
  set q := Real.sqrt (1 - b ^ 2)
  have hp : p ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha1
  have hq : q ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hb1
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hcs : a * b + p * q ≤ 1 := by nlinarith [sq_nonneg (a - b), sq_nonneg (p - q)]
  have hkey : s * p + t * q ≤ Real.sqrt (1 - (s * a + t * b) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have ht' : t = 1 - s := by linarith
    subst ht'
    nlinarith [mul_nonneg hs ht, hcs]
  nlinarith

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    1 - Real.sqrt (1 - (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) ^ 2) ≤
      ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX ∧
    (ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX ≤ 1 →
      ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
        Real.sqrt ((ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX) *
          (2 - (ExpectedPhiLoss DX η Real.exp h -
            ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX)))) := by
  set ψ : ℝ → ℝ := fun θ => 1 - Real.sqrt (1 - θ ^ 2) with hψ
  -- the disagreement indicator
  let D : X → Prop := fun x => (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
  let Z : X → ℝ := fun x => 2 * |BayesScore η x| * (if D x then (1 : ℝ) else 0)
  have hb_meas : Measurable (fun x => BayesScore η x) := by
    unfold BayesScore; fun_prop
  have hDmeas : MeasurableSet {x | D x} := by
    have h1 : MeasurableSet {x | h x < 0} := measurableSet_lt hh_meas measurable_const
    have h2 : MeasurableSet {x | 0 ≤ BayesScore η x} := measurableSet_le measurable_const hb_meas
    have h3 : MeasurableSet {x | 0 ≤ h x} := measurableSet_le measurable_const hh_meas
    have h4 : MeasurableSet {x | BayesScore η x < 0} := measurableSet_lt hb_meas measurable_const
    exact (h1.inter h2).union (h3.inter h4)
  have hZmeas : Measurable Z := by
    have : Measurable (fun x => if D x then (1 : ℝ) else 0) :=
      Measurable.ite hDmeas measurable_const measurable_const
    exact (measurable_const.mul hb_meas.abs).mul this
  have hb_le : ∀ x, |BayesScore η x| ≤ 1 / 2 := by
    intro x; unfold BayesScore; rw [abs_le]; constructor <;> linarith [(hη x).1, (hη x).2]
  have hZ01 : ∀ x, Z x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have := hb_le x
    have := abs_nonneg (BayesScore η x)
    simp only [Z]
    split_ifs <;> constructor <;> linarith
  have hZint : Integrable Z DX :=
    Integrable.of_bound hZmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ01 x).1]; exact (hZ01 x).2)
  have hψcont : Continuous ψ := by rw [hψ]; fun_prop
  have hψZint : Integrable (ψ ∘ Z) DX :=
    Integrable.of_bound (hψcont.measurable.comp hZmeas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        simp only [Function.comp, hψ]
        have h1 : 0 ≤ 1 - Z x ^ 2 := by nlinarith [(hZ01 x).1, (hZ01 x).2]
        have h2 : Real.sqrt (1 - Z x ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (Z x)]
        rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg (1 - Z x ^ 2)])
  -- excess risk equals ∫ Z
  have hR : ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) = ∫ x, Z x ∂DX := by
    rw [excess_error_eq_bayes_score_indicator_diff DX η hη_meas hη h hh_meas]
    congr 1; funext x
    have := bayes_score_indicator_diff_eq_abs (h x) (BayesScore η x)
    simp only [Z, D]
    rw [mul_assoc, this]; ring
  -- Jensen
  have hJ : ψ (∫ x, Z x ∂DX) ≤ ∫ x, ψ (Z x) ∂DX :=
    psi_convex.map_integral_le hψcont.continuousOn isClosed_Icc
      (Filter.Eventually.of_forall hZ01) hZint hψZint
  -- pointwise comparison
  have hsq_int : Integrable (fun x => 2 * Real.sqrt (η x * (1 - η x))) DX := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    have h0 := (hη x).1
    have h1 := (hη x).2
    have hq : η x * (1 - η x) ≤ 1 / 4 := by nlinarith [sq_nonneg (η x - 1 / 2)]
    have : Real.sqrt (η x * (1 - η x)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hpt : ∀ x, ψ (Z x) ≤ PhiLossPointwise η Real.exp x (h x) -
      2 * Real.sqrt (η x * (1 - η x)) := by
    intro x
    have h0 := (hη x).1
    have h1 := (hη x).2
    -- AM-GM lower bound
    have hamgm : 2 * Real.sqrt (η x * (1 - η x)) ≤ PhiLossPointwise η Real.exp x (h x) := by
      simp only [PhiLossPointwise]
      set A := η x * Real.exp (-h x)
      set B := (1 - η x) * Real.exp (h x)
      have hA : 0 ≤ A := by positivity
      have hB : 0 ≤ B := mul_nonneg (by linarith) (Real.exp_pos _).le
      have hAB : η x * (1 - η x) = A * B := by
        simp only [A, B]
        have : Real.exp (-h x) * Real.exp (h x) = 1 := by rw [← Real.exp_add]; simp
        calc η x * (1 - η x) = η x * (1 - η x) * (Real.exp (-h x) * Real.exp (h x)) := by
              rw [this, mul_one]
          _ = _ := by ring
      rw [hAB]
      have hs := Real.sq_sqrt (mul_nonneg hA hB)
      have hs0 := Real.sqrt_nonneg (A * B)
      nlinarith [sq_nonneg (A - B), sq_nonneg (A + B - 2 * Real.sqrt (A * B))]
    by_cases hD : D x
    · have hZ : Z x = 2 * |BayesScore η x| := by simp only [Z, if_pos hD, mul_one]
      have hdis : h x * BayesScore η x ≤ 0 := by
        rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact mul_nonpos_of_nonpos_of_nonneg p1.le p2
        · exact mul_nonpos_of_nonneg_of_nonpos p1 p2.le
      have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
      have hΦ0 := phi_zero_le_phi_loss_of_disagreement η Real.exp hconv
        (fun a b hab => Real.exp_le_exp.2 hab) x (hη x) (h x) hdis
      rw [Real.exp_zero] at hΦ0
      have e1 : (2 * |BayesScore η x|) ^ 2 = 1 - 4 * (η x * (1 - η x)) := by
        rw [mul_pow, sq_abs]; unfold BayesScore; ring
      have e2 : Real.sqrt (1 - (2 * |BayesScore η x|) ^ 2) = 2 * Real.sqrt (η x * (1 - η x)) := by
        rw [e1, show 1 - (1 - 4 * (η x * (1 - η x))) = 2 ^ 2 * (η x * (1 - η x)) by ring,
          Real.sqrt_mul' _ (by nlinarith), Real.sqrt_sq (by norm_num)]
      simp only [hψ, hZ, e2]
      linarith
    · have hZ : Z x = 0 := by simp only [Z, if_neg hD, mul_zero]
      simp only [hψ, hZ]
      norm_num
      linarith
  have hI : ∫ x, ψ (Z x) ∂DX ≤
      ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX := by
    unfold ExpectedPhiLoss
    rw [← integral_sub hh_int hsq_int]
    exact integral_mono hψZint (hh_int.sub hsq_int) hpt
  have part1 : ψ (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) ≤
      ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX := by
    rw [hR]; exact hJ.trans hI
  refine ⟨part1, fun hle => ?_⟩
  -- invert ψ
  set θ := ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) with hθ
  set Δ := ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX with hΔ
  have hθ0 : 0 ≤ θ := by rw [hR]; exact integral_nonneg fun x => (hZ01 x).1
  have hθ1 : θ ≤ 1 := by
    rw [hR]
    calc ∫ x, Z x ∂DX ≤ ∫ _x, (1 : ℝ) ∂DX := integral_mono hZint (integrable_const 1)
          (fun x => (hZ01 x).2)
      _ = 1 := by simp
  have hp : 1 - Δ ≤ Real.sqrt (1 - θ ^ 2) := by
    have := part1; simp only [hψ] at this; linarith
  have hΔ0 : 0 ≤ Δ := by
    have := part1; simp only [hψ] at this
    have : Real.sqrt (1 - θ ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg θ]
    linarith
  apply Real.le_sqrt_of_sq_le
  have h1 : (1 - Δ) ^ 2 ≤ 1 - θ ^ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - θ ^ 2 by nlinarith)
    have : 0 ≤ 1 - Δ := by linarith
    nlinarith [Real.sqrt_nonneg (1 - θ ^ 2)]
  nlinarith
