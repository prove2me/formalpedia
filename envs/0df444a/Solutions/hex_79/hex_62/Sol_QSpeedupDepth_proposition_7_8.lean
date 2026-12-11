-- Prove2me | solution 1 for QSpeedupDepth.proposition_7_8
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:59:56.941147+00:00
-- url     : https://prove2.me/submissions/8326f09b-585e-4831-b825-69336e0acaad

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

open Finset in
theorem aux_quad {r : ℕ} (p : Fin r → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (6 / Real.pi ^ 2) * (∑ j : Fin r, Real.sqrt (p j)) ^ 2 ≤
      ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j := by
  have hzeta : ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hsum_le : ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ∑ k ∈ Finset.range (r + 1), (1 / (k : ℝ) ^ 2) := by
      have hinj : Function.Injective (fun j : Fin r ↦ r - j.val) := fun j₁ j₂ h ↦ by
        ext
        have h1 := j₁.isLt
        have h2 := j₂.isLt
        dsimp only at h
        omega
      have hmap : ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹ =
          ∑ k ∈ Finset.univ.image (fun j : Fin r ↦ r - j.val), (1 / (k : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.cast_sub j.isLt.le, one_div]
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨j, _, rfl⟩ := hk
      rw [Finset.mem_range]; omega
    have htsum : ∑ k ∈ Finset.range (r + 1), (1 / (k : ℝ) ^ 2) ≤
        ∑' k : ℕ, (1 / (k : ℝ) ^ 2) :=
      hasSum_zeta_two.summable.sum_le_tsum (Finset.range (r + 1)) fun k _ ↦ by positivity
    rw [hasSum_zeta_two.tsum_eq] at htsum
    exact hsum_le.trans htsum
  have hcs : (∑ j : Fin r, Real.sqrt (p j)) ^ 2 ≤
      (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
        (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
    have hrew : ∑ j : Fin r, Real.sqrt (p j) =
        ∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
          Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : (0 : ℝ) < (r - (j : ℕ) : ℝ) := by
        have : ((j : ℕ) : ℝ) < (r : ℝ) := Nat.cast_lt.mpr j.isLt
        linarith
      rw [← Real.sqrt_mul (by positivity), inv_mul_cancel_left₀ (by positivity)]
    rw [hrew]
    calc (∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
            Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2) * p j)) ^ 2
        ≤ (∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2)⁻¹) ^ 2) *
            (∑ j : Fin r, Real.sqrt (((r - (j : ℕ) : ℝ) ^ 2) * p j) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2)⁻¹) *
            (∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (by positivity)
          · refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg (sq_nonneg _) (hp j))
  have hpi : 0 < Real.pi ^ 2 := by positivity
  calc (6 / Real.pi ^ 2) * (∑ j : Fin r, Real.sqrt (p j)) ^ 2
      ≤ (6 / Real.pi ^ 2) * ((Real.pi ^ 2 / 6) *
          ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hcs.trans (mul_le_mul_of_nonneg_right hzeta
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hp j)))
    _ = ∑ j : Fin r, ((r - (j : ℕ) : ℝ) ^ 2) * p j := by field_simp [hpi.ne']

namespace QSpeedupDepth

theorem proposition_7_8_proved : ∀ (N r : ℕ) (D : Fin r → SetDist N), (∀ k, IsSetDist (D k)) →
    ∀ x y : Cube N,
      6 / Real.pi ^ 2 * (∑ k : Fin r, Real.sqrt (prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2 ≤
        ∑ k : Fin r, ((r : ℝ) - k) ^ 2 * prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i) := by
  intro N r D hD x y
  -- p k ≥ 0
  have hp : ∀ k, 0 ≤ prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i) := by
    intro k
    unfold prS
    exact Finset.sum_nonneg fun S _ => (hD k).1 S
  -- weight identification: ((r:ℕ)-(k:ℕ):ℝ) = (r:ℝ)-(k:ℝ)
  have hmain := aux_quad (fun k => prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i)) hp
  refine hmain.trans_eq ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rfl

end QSpeedupDepth

theorem solution : ∀ (N r : ℕ) (D : Fin r → QSpeedupDepth.SetDist N), (∀ k, QSpeedupDepth.IsSetDist (D k)) →
    ∀ x y : QSpeedupDepth.Cube N,
      6 / Real.pi ^ 2 * (∑ k : Fin r, Real.sqrt (QSpeedupDepth.prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2 ≤
        ∑ k : Fin r, ((r : ℝ) - k) ^ 2 * QSpeedupDepth.prS (D k) (fun S => ∃ i ∈ S, x i ≠ y i) :=
  QSpeedupDepth.proposition_7_8_proved

