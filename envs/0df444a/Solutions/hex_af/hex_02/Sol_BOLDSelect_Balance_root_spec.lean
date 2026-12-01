-- Prove2me | solution 1 for BOLDSelect.Balance.root_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:36:00.41459+00:00
-- url     : https://prove2.me/submissions/8647eaee-44be-4669-b5a9-756fac95d554

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom

open MeasureTheory Filter Topology Set
open BOLDSelect.Balance
open scoped ENNReal

namespace BOLDSelect.Balance.Aux

theorem X_rateD_nonpos {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) (u : ℝ) (hu : u ≤ θ)
    (hdom : ∀ v ∈ Icc u θ, (v, θ) ∈ effDom Fam x) : rateD Fam x u θ ≤ 0 := by
  rcases hu.eq_or_lt with rfl | hlt
  · rw [rateD_self_eq_zero Fam x u hP hint hmean]
  have hfin : ∀ v ∈ Icc u θ, rateI Fam x v θ ≠ ⊤ := fun v hv => interior_subset (hdom v hv)
  have hconv := rateI_toReal_convexOn Fam x θ hP (Icc u θ) (convex_Icc u θ) hfin
  have hd := rateI_differentiableAt_of_mem_effDom Fam x u θ hP (hdom u ⟨le_rfl, hu⟩)
  have := hconv.deriv_le_slope ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hlt hd
  unfold rateD
  refine this.trans ?_
  rw [slope_def_field, rateI_self_eq_zero Fam x θ hP hint hmean, EReal.toReal_zero]
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith [EReal.toReal_nonneg (rateI_nonneg Fam x u θ hP)]
  · linarith

theorem X_rateD_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) (u : ℝ) (hu : θ ≤ u)
    (hdom : ∀ v ∈ Icc θ u, (v, θ) ∈ effDom Fam x) : 0 ≤ rateD Fam x u θ := by
  rcases hu.eq_or_lt with rfl | hlt
  · rw [rateD_self_eq_zero Fam x θ hP hint hmean]
  have hfin : ∀ v ∈ Icc θ u, rateI Fam x v θ ≠ ⊤ := fun v hv => interior_subset (hdom v hv)
  have hconv := rateI_toReal_convexOn Fam x θ hP (Icc θ u) (convex_Icc θ u) hfin
  have hd := rateI_differentiableAt_of_mem_effDom Fam x u θ hP (hdom u ⟨hu, le_rfl⟩)
  have := hconv.slope_le_deriv ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hlt hd
  unfold rateD
  refine le_trans ?_ this
  rw [slope_def_field, rateI_self_eq_zero Fam x θ hP hint hmean, EReal.toReal_zero]
  apply div_nonneg
  · linarith [EReal.toReal_nonneg (rateI_nonneg Fam x u θ hP)]
  · linarith

theorem X_exists_root_le {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (hle : θ x ≤ θ y)
    (hPx : IsProbabilityMeasure (Fam x (θ x))) (hix : Integrable id (Fam x (θ x)))
    (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hPy : IsProbabilityMeasure (Fam y (θ y))) (hiy : Integrable id (Fam y (θ y)))
    (hmy : ∫ t, t ∂(Fam y (θ y)) = θ y)
    (hdx : ∀ u ∈ Icc (θ x) (θ y), (u, θ x) ∈ effDom Fam x)
    (hdy : ∀ u ∈ Icc (θ x) (θ y), (u, θ y) ∈ effDom Fam y) :
    ∃ u ∈ Icc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 := by
  set h : ℝ → ℝ := fun u => (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y)
  have ha : h (θ x) ≤ 0 := by
    simp only [h, rateD_self_eq_zero Fam x (θ x) hPx hix hmx, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (X_rateD_nonpos Fam y (θ y) hPy hiy hmy (θ x) hle hdy)
  have hb : 0 ≤ h (θ y) := by
    simp only [h, rateD_self_eq_zero Fam y (θ y) hPy hiy hmy, mul_zero, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (X_rateD_nonneg Fam x (θ x) hPx hix hmx (θ y) hle hdx)
  rcases ha.eq_or_lt with ha0 | ha0
  · exact ⟨θ x, ⟨le_rfl, hle⟩, ha0⟩
  rcases hb.eq_or_lt with hb0 | hb0
  · exact ⟨θ y, ⟨hle, le_rfl⟩, hb0.symm⟩
  set g : ℝ → ℝ := fun u => (N x : ℝ) * (rateI Fam x u (θ x)).toReal +
    (N y : ℝ) * (rateI Fam y u (θ y)).toReal
  have hg : ∀ u ∈ Icc (θ x) (θ y), HasDerivWithinAt g (h u) (Icc (θ x) (θ y)) u := by
    intro u hu
    have d1 := (rateI_differentiableAt_of_mem_effDom Fam x u (θ x) hPx (hdx u hu)).hasDerivAt
    have d2 := (rateI_differentiableAt_of_mem_effDom Fam y u (θ y) hPy (hdy u hu)).hasDerivAt
    exact ((d1.const_mul (N x : ℝ)).add (d2.const_mul (N y : ℝ))).hasDerivWithinAt
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hle hg ha0 hb0
  exact ⟨c, Ioo_subset_Icc_self hc, hc0⟩

end BOLDSelect.Balance.Aux

open BOLDSelect.Balance BOLDSelect.Balance.Aux

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M)
    (hPx : IsProbabilityMeasure (Fam x (θ x))) (hix : Integrable id (Fam x (θ x)))
    (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hPy : IsProbabilityMeasure (Fam y (θ y))) (hiy : Integrable id (Fam y (θ y)))
    (hmy : ∫ t, t ∂(Fam y (θ y)) = θ y)
    (hdx : ∀ u ∈ uIcc (θ x) (θ y), (u, θ x) ∈ effDom Fam x)
    (hdy : ∀ u ∈ uIcc (θ x) (θ y), (u, θ y) ∈ effDom Fam y) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) ∧
      (N x : ℝ) * rateD Fam x (root Fam N θ x y) (θ x) +
        (N y : ℝ) * rateD Fam y (root Fam N θ x y) (θ y) = 0 := by
  have hex : ∃ u ∈ uIcc (θ x) (θ y),
      (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0 := by
    rcases le_total (θ x) (θ y) with hle | hle
    · rw [uIcc_of_le hle] at hdx hdy ⊢
      exact X_exists_root_le Fam N θ x y hle hPx hix hmx hPy hiy hmy hdx hdy
    · rw [uIcc_of_ge hle] at hdx hdy ⊢
      obtain ⟨u, hu, h⟩ := X_exists_root_le Fam N θ y x hle hPy hiy hmy hPx hix hmx hdy hdx
      exact ⟨u, hu, by linarith⟩
  unfold root
  rw [dif_pos hex]
  exact hex.choose_spec
