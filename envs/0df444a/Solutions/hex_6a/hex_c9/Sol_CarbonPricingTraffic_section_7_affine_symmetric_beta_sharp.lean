-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_symmetric_beta_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:37:51.679461+00:00
-- url     : https://prove2.me/submissions/5e890b2d-ff19-46d4-8996-1ab7ee66472c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (s : ℝ) (hs : 0 < s) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun p q => if p.2 = q.2 then 1 else if p.2 = 0 then -s else s
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q
    (∀ z : N.Flow, ∑ p, z p * ∑ q, A p q * z q = ∑ p, z p ^ 2) ∧
    ∃ x y : N.Flow, (∀ p, 0 ≤ x p) ∧ (∀ p, 0 ≤ y p) ∧ ∑ p, τ x p * x p = 1 ∧
      ∑ p, (τ x p - τ y p) * y p = 1 / 4 + s ^ 2 / 4 ∧
      1 / 4 * ∑ p, τ x p * x p < ∑ p, (τ x p - τ y p) * y p := by
  intro N A τ
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
  have A00 : A ⟨(), 0⟩ ⟨(), 0⟩ = 1 := by simp [A]
  have A01 : A ⟨(), 0⟩ ⟨(), 1⟩ = -s := by simp [A]
  have A10 : A ⟨(), 1⟩ ⟨(), 0⟩ = s := by simp [A]
  have A11 : A ⟨(), 1⟩ ⟨(), 1⟩ = 1 := by simp [A]
  refine ⟨fun z => ?_, ?_⟩
  · simp only [hsum, A00, A01, A10, A11]
    ring
  · refine ⟨fun p => if p.2 = 0 then 1 else 0, fun p => if p.2 = 0 then 1 / 2 else s / 2,
      fun p => ?_, fun p => ?_, ?_, ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · dsimp only; split_ifs <;> positivity
    · show ∑ p, (∑ q, A p q * (if q.2 = 0 then (1 : ℝ) else 0)) * (if p.2 = 0 then 1 else 0) = 1
      simp only [hsum, A00, A01, A10, A11]
      simp
    · show ∑ p, ((∑ q, A p q * (if q.2 = 0 then (1 : ℝ) else 0)) -
          ∑ q, A p q * (if q.2 = 0 then 1 / 2 else s / 2)) *
          (if p.2 = 0 then 1 / 2 else s / 2) = 1 / 4 + s ^ 2 / 4
      simp only [hsum, A00, A01, A10, A11]
      simp
      ring
    · have e1 : ∑ p, (∑ q, A p q * (if q.2 = 0 then (1 : ℝ) else 0)) *
          (if p.2 = 0 then 1 else 0) = 1 := by
        simp only [hsum, A00, A01, A10, A11]
        simp
      have e2 : ∑ p, ((∑ q, A p q * (if q.2 = 0 then (1 : ℝ) else 0)) -
          ∑ q, A p q * (if q.2 = 0 then 1 / 2 else s / 2)) *
          (if p.2 = 0 then 1 / 2 else s / 2) = 1 / 4 + s ^ 2 / 4 := by
        simp only [hsum, A00, A01, A10, A11]
        simp
        ring
      show 1 / 4 * ∑ p, (∑ q, A p q * (if q.2 = 0 then (1 : ℝ) else 0)) *
          (if p.2 = 0 then 1 else 0) < ∑ p, ((∑ q, A p q * (if q.2 = 0 then (1 : ℝ) else 0)) -
          ∑ q, A p q * (if q.2 = 0 then 1 / 2 else s / 2)) * (if p.2 = 0 then 1 / 2 else s / 2)
      rw [e1, e2]
      nlinarith [sq_pos_of_pos hs]
