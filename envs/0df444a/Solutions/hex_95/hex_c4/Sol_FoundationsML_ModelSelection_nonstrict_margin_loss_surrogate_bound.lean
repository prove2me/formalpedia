-- Prove2me | solution 1 for FoundationsML.ModelSelection.nonstrict_margin_loss_surrogate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:25:57.55869+00:00
-- url     : https://prove2.me/submissions/9158cf7b-f5ac-43be-9a98-0f276604d80d

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_a5.hex_12.Thm_FoundationsML_ModelSelection_nonstrict_margin_loss_excess_error
import Theorems.hex_7e.hex_d8.Thm_FoundationsML_ModelSelection_excess_error_identity
import Theorems.hex_76.hex_1d.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_of_zero_le

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦzero : ∀ w, 0 ≤ w → Φ 0 ≤ Φ w)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    (∫ x, (η x * (if h x ≤ 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if 0 ≤ h x then (1 : ℝ) else 0)) ∂DX) -
      ∫ x, min (η x) (1 - η x) ∂DX ≤
    2 * c * (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) ^ (1 / s) +
      (DX {x | h x = 0}).toReal := by
  have hb : Measurable (BayesScore η) := by
    unfold BayesScore; exact hη_meas.sub measurable_const
  have hid := (nonstrict_margin_loss_excess_error DX η hη_meas hη).1 h hh_meas
  have hex := excess_error_identity DX η hη_meas hη h hh_meas
  have h47 := convex_surrogate_bound_of_zero_le DX η hη_meas hη Φ hΦconv hΦzero hΦstar
    hΦstar_meas hΦstar_min hΦstar_int s c hs hc hbound h hh_meas hh_int
  rw [hid]
  -- measurability of the pieces
  have mA : Measurable (fun x => 2 * |η x - 1 / 2| *
      (if h x * (η x - 1 / 2) < 0 then (1 : ℝ) else 0)) :=
    (measurable_const.mul (hη_meas.sub measurable_const).abs).mul
      (Measurable.ite (measurableSet_lt (hh_meas.mul (hη_meas.sub measurable_const))
        measurable_const) measurable_const measurable_const)
  have mZ : Measurable (fun x => if h x = 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun hh_meas measurable_const) measurable_const
      measurable_const
  have mB : Measurable (fun x => (if h x = 0 then (1 : ℝ) else 0) * (1 / 2 + |η x - 1 / 2|)) :=
    mZ.mul (measurable_const.add (hη_meas.sub measurable_const).abs)
  have mM : Measurable (fun x => |BayesScore η x| *
      (if (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
        then (1 : ℝ) else 0)) := by
    refine hb.abs.mul (Measurable.ite ?_ measurable_const measurable_const)
    exact ((measurableSet_lt hh_meas measurable_const).inter
        (measurableSet_le measurable_const hb)).union
      ((measurableSet_le measurable_const hh_meas).inter (measurableSet_lt hb measurable_const))
  have bnd : ∀ x, |η x - 1 / 2| ≤ 1 / 2 := fun x => by
    obtain ⟨a, b⟩ := hη x; rw [abs_le]; constructor <;> linarith
  have iA : Integrable (fun x => 2 * |η x - 1 / 2| *
      (if h x * (η x - 1 / 2) < 0 then (1 : ℝ) else 0)) DX := by
    refine Integrable.of_bound mA.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => ?_))
    have := bnd x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    split_ifs <;> simp <;> linarith
  have iB : Integrable (fun x => (if h x = 0 then (1 : ℝ) else 0) *
      (1 / 2 + |η x - 1 / 2|)) DX := by
    refine Integrable.of_bound mB.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => ?_))
    have := bnd x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / 2 + |η x - 1 / 2|)]
    split_ifs <;> simp <;> linarith
  have iZ : Integrable (fun x => if h x = 0 then (1 : ℝ) else 0) DX :=
    Integrable.of_bound mZ.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by split_ifs <;> simp))
  have iM : Integrable (fun x => |BayesScore η x| *
      (if (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
        then (1 : ℝ) else 0)) DX := by
    refine Integrable.of_bound mM.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => ?_))
    have h0 : |BayesScore η x| ≤ 1 / 2 := by simpa [BayesScore] using bnd x
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hi : |(if (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
        then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    exact mul_le_one₀ (h0.trans (by norm_num)) (abs_nonneg _) hi
  rw [integral_add iA iB]
  -- A ≤ 2 * M
  have hA : ∫ x, 2 * |η x - 1 / 2| * (if h x * (η x - 1 / 2) < 0 then (1 : ℝ) else 0) ∂DX ≤
      2 * ∫ x, |BayesScore η x| *
        (if (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
          then (1 : ℝ) else 0) ∂DX := by
    rw [← integral_const_mul]
    refine integral_mono iA (iM.const_mul 2) (fun x => ?_)
    simp only [BayesScore]
    by_cases hp : h x * (η x - 1 / 2) < 0
    · have hM : (h x < 0 ∧ 0 ≤ η x - 1 / 2) ∨ (0 ≤ h x ∧ η x - 1 / 2 < 0) := by
        rcases lt_or_gt_of_ne (show h x ≠ 0 by
            rintro h0; rw [h0, zero_mul] at hp; exact lt_irrefl 0 hp) with h1 | h1
        · left; exact ⟨h1, by nlinarith⟩
        · right; exact ⟨h1.le, by nlinarith⟩
      simp only [hp, hM, if_true]; ring_nf; rfl
    · simp only [hp, if_false, mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (ite_nonneg zero_le_one le_rfl))
  -- B ≤ P(h = 0)
  have hB : ∫ x, (if h x = 0 then (1 : ℝ) else 0) * (1 / 2 + |η x - 1 / 2|) ∂DX ≤
      (DX {x | h x = 0}).toReal := by
    have e : (fun x => if h x = 0 then (1 : ℝ) else 0) = {x | h x = 0}.indicator 1 := by
      funext x; simp [Set.indicator]
    have hz : ∫ x, (if h x = 0 then (1 : ℝ) else 0) ∂DX = (DX {x | h x = 0}).toReal := by
      rw [e, integral_indicator_one (measurableSet_eq_fun hh_meas measurable_const)]; rfl
    rw [← hz]
    refine integral_mono iB iZ (fun x => ?_)
    have := bnd x
    split_ifs <;> simp <;> linarith
  linarith
