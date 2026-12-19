-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_separate_steps_residual_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:19:48.069737+00:00
-- url     : https://prove2.me/submissions/ec7f9c42-5610-4175-9860-3d9854445cad

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_22.hex_68.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate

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
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ≤
      Real.sqrt (∑ j, (l j - max 0 (l j + α * w j *
        (Inst.totalExt (Inst.constExt g) j (xs l) - B j))) ^ 2 / w j) := by
  set P : J → ℝ := fun j => max 0 (l j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))
    with hP
  have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  -- one exact weighted step contracts the weighted distance to λ*
  let lam' : ℕ → J → ℝ := fun n => Nat.rec l
    (fun _ l' j => max 0 (l' j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l') - B j))) n
  have h := section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate N τ μ hμ hsm g B w hw
    xs hxs ls hls xstar hxstar hB hcs κ hκ α hα hακ hαC lam' hl (fun n j => rfl) 1
  have hl1 : lam' 1 = P := rfl
  have hl0 : lam' 0 = l := rfl
  rw [hl1, hl0, pow_one] at h
  have hA : Real.sqrt (∑ j, (P j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt h
  -- triangle inequality in the weighted norm
  have htri := MNoisy.sqrt_sum_add_le (fun j => (l j - P j) / Real.sqrt (w j))
    (fun j => (P j - ls j) / Real.sqrt (w j))
  have hsplit : ∑ j, (l j - ls j) ^ 2 / w j =
      ∑ j, ((l j - P j) / Real.sqrt (w j) + (P j - ls j) / Real.sqrt (w j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
  have e1 : ∑ j, ((l j - P j) / Real.sqrt (w j)) ^ 2 = ∑ j, (l j - P j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => (hws j _).symm
  have e2 : ∑ j, ((P j - ls j) / Real.sqrt (w j)) ^ 2 = ∑ j, (P j - ls j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => (hws j _).symm
  rw [← hsplit, e1, e2] at htri
  change _ ≤ Real.sqrt (∑ j, (l j - P j) ^ 2 / w j)
  have e : (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) =
      Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) -
        Real.sqrt (1 - α * κ) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) := by ring
  rw [e]
  linarith
