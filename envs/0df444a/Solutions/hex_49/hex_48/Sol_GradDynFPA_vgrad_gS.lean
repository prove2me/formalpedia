-- Prove2me | solution 1 for GradDynFPA.vgrad_gS
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:42:35.409663+00:00
-- url     : https://prove2.me/submissions/b5c73950-8867-4bd7-a00b-f1fe76be95fd

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS

open GradDynFPA Finset

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (c : α → ℝ)
    (x : α → ℝ) :
    DifferentiableAt ℝ (gS S c) x ∧
    ∀ a, vgrad (gS S c) x a =
      (1 - ∑ b, c b * x b) *
          (if a ∈ S then -x a else (1 - ∑ b ∈ univ \ S, x b) / ((univ \ S).card : ℝ)) -
        hS S x * c a := by
  set k : ℝ := ((univ \ S).card : ℝ)
  -- derivative of hS
  have hsum : HasFDerivAt (fun y : α → ℝ => ∑ b ∈ univ \ S, y b)
      (∑ b ∈ univ \ S, (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum (fun b _ => hasFDerivAt_apply b x)
  have hsq : HasFDerivAt (fun y : α → ℝ => ∑ b ∈ S, y b ^ 2)
      (∑ b ∈ S, (2 * x b) • (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)) x := by
    apply HasFDerivAt.fun_sum
    intro b _
    have hb : HasFDerivAt (fun y : α → ℝ => y b) (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ) x :=
      hasFDerivAt_apply b x
    have := hb.mul hb
    have e1 : (fun y : α → ℝ => y b ^ 2) = (fun y => y b) * (fun y => y b) := by
      funext y; simp [sq]
    have e2 : (2 * x b) • (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ) =
        x b • ContinuousLinearMap.proj b + x b • ContinuousLinearMap.proj b := by
      rw [two_mul, add_smul]
    rw [e1, e2]; exact this
  have h1 : HasFDerivAt (fun y : α → ℝ => (1 - ∑ b ∈ univ \ S, y b) ^ 2)
      ((2 * (1 - ∑ b ∈ univ \ S, x b)) • (-(∑ b ∈ univ \ S, (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)))) x := by
    have := (hsum.const_sub 1).pow 2
    simpa [pow_one, mul_comm] using this
  have hH : HasFDerivAt (hS S)
      ((-(1 / (2 * k))) • ((2 * (1 - ∑ b ∈ univ \ S, x b)) •
          (-(∑ b ∈ univ \ S, (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)))) -
        (1 / 2 : ℝ) • (∑ b ∈ S, (2 * x b) • (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ))) x := by
    have := (h1.const_mul (-(1 / (2 * k)))).sub (hsq.const_mul (1 / 2))
    exact this
  have hlin : HasFDerivAt (fun y : α → ℝ => 1 - ∑ b, c b * y b)
      (-(∑ b, c b • (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ))) x := by
    have : HasFDerivAt (fun y : α → ℝ => ∑ b, c b * y b) (∑ b, c b • (ContinuousLinearMap.proj b : (α → ℝ) →L[ℝ] ℝ)) x := by
      apply HasFDerivAt.fun_sum
      intro b _
      exact (hasFDerivAt_apply b x).const_mul (c b)
    exact this.const_sub 1
  have hG := hH.mul hlin
  refine ⟨hG.differentiableAt, fun a => ?_⟩
  have hgS : gS S c = hS S * fun y => (1 - ∑ b, c b * y b) := rfl
  rw [vgrad, hgS, hG.fderiv]
  by_cases ha : a ∈ S
  · simp [ha, Pi.single_apply, Finset.sum_ite_eq']
    ring
  · simp [ha, Pi.single_apply, Finset.sum_ite_eq']
    rw [show k = ((univ \ S).card : ℝ) from rfl]
    by_cases hk : ((univ \ S).card : ℝ) = 0
    · simp [hk]
    · field_simp
      ring
