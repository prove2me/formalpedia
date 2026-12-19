-- Prove2me | solution 1 for UniformKIV.smoothDensity_tilt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:29:02.340941+00:00
-- url     : https://prove2.me/submissions/fcde2611-a65e-449d-a39d-30eb644b49f1

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity
import Theorems.hex_3d.hex_10.Thm_MeasureTheory_pi_withDensity

open MeasureTheory UniformKIV

namespace ZTilt

lemma intg {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin k) → F} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) a).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (hb.mono fun y hy => hC y (mem_closedBall_zero_iff.2 hy))

/-- Pointwise completion of the square. -/
lemma kernel_shift {k : ℕ} (β : ℝ) (hβ : β ≠ 0) (h z S : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-‖z - β ^ 2 • h - S‖ ^ 2 / (2 * β ^ 2)) * Real.exp (inner ℝ h S) =
      Real.exp (inner ℝ h z - β ^ 2 * ‖h‖ ^ 2 / 2) * Real.exp (-‖z - S‖ ^ 2 / (2 * β ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have e : z - β ^ 2 • h - S = (z - S) - β ^ 2 • h := by abel
  rw [e, @norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg β), inner_sub_left]
  have hb2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  rw [real_inner_comm z h, real_inner_comm S h]
  field_simp
  ring

end ZTilt

open ZTilt

theorem solution {k : ℕ} (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure ρ] (a : ℝ) (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (β : ℝ) (hβ : β ≠ 0)
    (h z : EuclideanSpace ℝ (Fin k)) :
    smoothDensity n ρ β z =
      (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ρ) ^ n *
        Real.exp (β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h z) *
        smoothDensity n (tilt ρ ((Real.sqrt n)⁻¹ • h)) β (z - β ^ 2 • h) := by
  set v : EuclideanSpace ℝ (Fin k) := (Real.sqrt n)⁻¹ • h with hv
  have iE : Integrable (fun y => Real.exp (inner ℝ v y)) ρ := intg hb (by fun_prop)
  have hM : 0 < ∫ y, Real.exp (inner ℝ v y) ∂ρ := integral_exp_pos iE
  obtain ⟨M, hMdef⟩ : ∃ M, ∫ y, Real.exp (inner ℝ v y) ∂ρ = M := ⟨_, rfl⟩
  rw [hMdef] at hM ⊢
  -- the tilted product measure
  set g : EuclideanSpace ℝ (Fin k) → ENNReal := fun y =>
    ENNReal.ofReal (Real.exp (inner ℝ v y) / M) with hg
  have hgm : Measurable g := by fun_prop
  have htilt : tilt ρ v = ρ.withDensity g := by
    unfold tilt; rw [hMdef]
  have : IsFiniteMeasure (ρ.withDensity g) :=
    isFiniteMeasure_withDensity_ofReal (intg hb (by fun_prop :
      Continuous fun y : EuclideanSpace ℝ (Fin k) => Real.exp (inner ℝ v y) / M)).2
  have hpi : Measure.pi (fun _ : Fin n => tilt ρ v) =
      (Measure.pi fun _ : Fin n => ρ).withDensity (fun x => ∏ i, g (x i)) := by
    rw [htilt]
    exact MeasureTheory.pi_withDensity (fun _ => ρ) (fun _ => g) (fun _ => hgm)
  have hpm : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin k) => ∏ i, g (x i) :=
    Finset.measurable_prod _ fun i _ => hgm.comp (measurable_pi_apply i)
  have hlt : ∀ x : Fin n → EuclideanSpace ℝ (Fin k), ∏ i, g (x i) < ⊤ := fun x =>
    ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top
  unfold smoothDensity
  rw [hpi, integral_withDensity_eq_integral_toReal_smul hpm (Filter.Eventually.of_forall hlt)]
  -- pointwise identity
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin k),
      (∏ i, g (x i)).toReal • ((Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k *
        Real.exp (-‖z - β ^ 2 • h - (Real.sqrt n)⁻¹ • ∑ i, x i‖ ^ 2 / (2 * β ^ 2))) =
      (M ^ n)⁻¹ * Real.exp (inner ℝ h z - β ^ 2 * ‖h‖ ^ 2 / 2) *
        ((Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k *
          Real.exp (-‖z - (Real.sqrt n)⁻¹ • ∑ i, x i‖ ^ 2 / (2 * β ^ 2))) := by
    intro x
    have hprod : (∏ i, g (x i)).toReal =
        Real.exp (inner ℝ h ((Real.sqrt n)⁻¹ • ∑ i, x i)) / M ^ n := by
      rw [ENNReal.toReal_prod]
      simp only [hg]
      rw [Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hM.le)]
      rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← inner_sum, hv, real_inner_smul_left, real_inner_smul_right]
    rw [hprod, smul_eq_mul]
    have := kernel_shift β hβ h z ((Real.sqrt n)⁻¹ • ∑ i, x i)
    calc Real.exp (inner ℝ h ((Real.sqrt n)⁻¹ • ∑ i, x i)) / M ^ n *
          ((Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k *
            Real.exp (-‖z - β ^ 2 • h - (Real.sqrt n)⁻¹ • ∑ i, x i‖ ^ 2 / (2 * β ^ 2)))
        = (M ^ n)⁻¹ * (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k *
          (Real.exp (-‖z - β ^ 2 • h - (Real.sqrt n)⁻¹ • ∑ i, x i‖ ^ 2 / (2 * β ^ 2)) *
            Real.exp (inner ℝ h ((Real.sqrt n)⁻¹ • ∑ i, x i))) := by ring
      _ = _ := by rw [this]; ring
  simp_rw [hpt]
  rw [integral_const_mul ((M ^ n)⁻¹ * Real.exp (inner ℝ h z - β ^ 2 * ‖h‖ ^ 2 / 2))]
  have hMn : 0 < M ^ n := pow_pos hM n
  set I := ∫ x : Fin n → EuclideanSpace ℝ (Fin k), (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k *
          Real.exp (-‖z - (Real.sqrt n)⁻¹ • ∑ i, x i‖ ^ 2 / (2 * β ^ 2)) ∂Measure.pi fun _ => ρ
  rw [show M ^ n * Real.exp (β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h z) *
      ((M ^ n)⁻¹ * Real.exp (inner ℝ h z - β ^ 2 * ‖h‖ ^ 2 / 2) * I) =
      (M ^ n * (M ^ n)⁻¹) * (Real.exp (β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h z) *
        Real.exp (inner ℝ h z - β ^ 2 * ‖h‖ ^ 2 / 2)) * I by ring,
    mul_inv_cancel₀ hMn.ne', ← Real.exp_add]
  have e0 : β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h z + (inner ℝ h z - β ^ 2 * ‖h‖ ^ 2 / 2) = 0 := by ring
  rw [e0, Real.exp_zero, one_mul, one_mul]
