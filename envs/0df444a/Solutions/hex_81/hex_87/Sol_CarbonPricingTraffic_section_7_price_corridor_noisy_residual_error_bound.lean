-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_residual_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:54.740055+00:00
-- url     : https://prove2.me/submissions/78eec076-9a51-47f9-a964-d7ba361c2ccc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_11.hex_17.Thm_CarbonPricingTraffic_section_7_price_corridor_residual_error_bound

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
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) (o : J → ℝ) (V : ℝ)
    (hV : Real.sqrt (∑ j, (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) ≤ V) :
    (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (l j - min (hi j) (max (lo j) (l j + α * (o j - B j)))) ^ 2) + α * V := by
  have hres := section_7_price_corridor_residual_error_bound N τ μ hμ hsm g B xs hxs ls xstar hxstar
    lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC l hl
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  set P : J → ℝ := fun j => min (hi j) (max (lo j)
    (l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))) with hP
  set Q : J → ℝ := fun j => min (hi j) (max (lo j) (l j + α * (o j - B j))) with hQ
  change _ ≤ Real.sqrt (∑ j, (l j - P j) ^ 2) at hres
  change _ ≤ Real.sqrt (∑ j, (l j - Q j) ^ 2) + α * V
  -- the exact and the observed step differ by at most α V
  have hterm : ∀ j, (Q j - P j) ^ 2 ≤
      (α * (o j - Inst.totalExt (Inst.constExt g) j (xs l))) ^ 2 := by
    intro j
    have h := hclamp j (l j + α * (o j - B j))
      (l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))
    have heq : l j + α * (o j - B j) - (l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j)) =
        α * (o j - Inst.totalExt (Inst.constExt g) j (xs l)) := by ring
    rw [heq] at h
    rw [← sq_abs, ← sq_abs (α * _)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hQP : Real.sqrt (∑ j, (Q j - P j) ^ 2) ≤ α * V := by
    calc Real.sqrt (∑ j, (Q j - P j) ^ 2)
        ≤ Real.sqrt (∑ j, (α * (o j - Inst.totalExt (Inst.constExt g) j (xs l))) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
      _ = α * Real.sqrt (∑ j, (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) := by
          simp only [mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
      _ ≤ α * V := mul_le_mul_of_nonneg_left hV hα.le
  -- triangle inequality
  have htri := MNoisy.sqrt_sum_add_le (fun j => l j - Q j) (fun j => Q j - P j)
  have hsplit : ∑ j, (l j - P j) ^ 2 = ∑ j, ((l j - Q j) + (Q j - P j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [← hsplit] at htri
  change Real.sqrt (∑ j, (l j - P j) ^ 2) ≤ Real.sqrt (∑ j, (l j - Q j) ^ 2) +
    Real.sqrt (∑ j, (Q j - P j) ^ 2) at htri
  linarith
