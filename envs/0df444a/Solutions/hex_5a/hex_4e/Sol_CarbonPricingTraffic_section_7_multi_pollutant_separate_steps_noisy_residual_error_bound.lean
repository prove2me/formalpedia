-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_noisy_residual_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:23:08.663167+00:00
-- url     : https://prove2.me/submissions/c35df719-c64b-485e-a798-7f82da76175f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_89.hex_92.Thm_CarbonPricingTraffic_section_7_multi_pollutant_separate_steps_residual_error_bound

namespace MNoisy

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MNoisy

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) (o : J → ℝ) (V : ℝ)
    (hV : Real.sqrt (∑ j, w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) ≤ V) :
    (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (l j - max 0 (l j + α * w j * (o j - B j))) ^ 2 / w j) + α * V := by
  have hres := section_7_multi_pollutant_separate_steps_residual_error_bound N τ μ hμ hsm g B w hw xs
    hxs ls hls xstar hxstar hB hcs κ hκ α hα hακ hαC l hl
  set P : J → ℝ := fun j => max 0 (l j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))
    with hP
  set Q : J → ℝ := fun j => max 0 (l j + α * w j * (o j - B j)) with hQ
  change _ ≤ Real.sqrt (∑ j, (l j - P j) ^ 2 / w j) at hres
  change _ ≤ Real.sqrt (∑ j, (l j - Q j) ^ 2 / w j) + α * V
  have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  -- the exact and the observed step differ by at most α V in the weighted norm
  have hterm : ∀ j, (Q j - P j) ^ 2 / w j ≤
      α ^ 2 * (w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) := by
    intro j
    have hwj : w j ≠ 0 := (hw j).ne'
    have hle : (Q j - P j) ^ 2 ≤ (α * w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l))) ^ 2 := by
      have h := abs_max_sub_max_le_abs (l j + α * w j * (o j - B j))
        (l j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j)) 0
      rw [max_comm (l j + α * w j * (o j - B j)),
        max_comm (l j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))] at h
      have heq : l j + α * w j * (o j - B j) -
          (l j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j)) =
          α * w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) := by ring
      rw [heq] at h
      rw [← sq_abs, ← sq_abs (α * w j * _)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have e : (α * w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l))) ^ 2 / w j =
        α ^ 2 * (w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) := by
      field_simp
    rw [← e]
    exact div_le_div_of_nonneg_right hle (hw j).le
  have hQP : Real.sqrt (∑ j, (Q j - P j) ^ 2 / w j) ≤ α * V := by
    calc Real.sqrt (∑ j, (Q j - P j) ^ 2 / w j)
        ≤ Real.sqrt (∑ j, α ^ 2 * (w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2)) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
      _ = α * Real.sqrt (∑ j, w j * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) := by
          rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
      _ ≤ α * V := mul_le_mul_of_nonneg_left hV hα.le
  -- weighted triangle inequality
  have htri := MNoisy.sqrt_sum_add_le (fun j => (l j - Q j) / Real.sqrt (w j))
    (fun j => (Q j - P j) / Real.sqrt (w j))
  have hsplit : ∑ j, (l j - P j) ^ 2 / w j =
      ∑ j, ((l j - Q j) / Real.sqrt (w j) + (Q j - P j) / Real.sqrt (w j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
  have e1 : ∑ j, ((l j - Q j) / Real.sqrt (w j)) ^ 2 = ∑ j, (l j - Q j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => (hws j _).symm
  have e2 : ∑ j, ((Q j - P j) / Real.sqrt (w j)) ^ 2 = ∑ j, (Q j - P j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => (hws j _).symm
  rw [← hsplit, e1, e2] at htri
  linarith
