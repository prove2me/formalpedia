-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_update_decay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:28:00.544132+00:00
-- url     : https://prove2.me/submissions/6b2046f5-9574-49cd-9e4f-f74fbb509d26

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_23.hex_57.Thm_CarbonPricingTraffic_section_7_price_corridor_linear_rate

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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤
      (1 + Real.sqrt (1 - α * κ)) * Real.sqrt (1 - α * κ) ^ n *
        Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) := by
  have hrate := section_7_price_corridor_linear_rate N τ μ hμ hsm g B xs hxs ls xstar hxstar lo hi
    hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 hstep
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hc : 0 ≤ 1 - α * κ := by linarith
  set s0 := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg _
  -- distance to λ* decays like q^n
  have hs : ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ q ^ n * s0 := by
    intro n
    have hpow : (1 - α * κ) ^ n = (q ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hc]
    calc Real.sqrt (∑ j, (lam n j - ls j) ^ 2)
        ≤ Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2) := Real.sqrt_le_sqrt (hrate n)
      _ = q ^ n * s0 := by
          rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hq0 n)]
  intro n
  -- triangle inequality through λ*
  have htri := MNoisy.sqrt_sum_add_le (fun j => lam n j - ls j) (fun j => ls j - lam (n + 1) j)
  have hsplit : ∑ j, (lam n j - lam (n + 1) j) ^ 2 =
      ∑ j, ((lam n j - ls j) + (ls j - lam (n + 1) j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  have hsym : ∑ j, (ls j - lam (n + 1) j) ^ 2 = ∑ j, (lam (n + 1) j - ls j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [← hsplit] at htri
  change Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ Real.sqrt (∑ j, (lam n j - ls j) ^ 2) +
    Real.sqrt (∑ j, (ls j - lam (n + 1) j) ^ 2) at htri
  rw [hsym] at htri
  have h1 := hs n
  have h2 := hs (n + 1)
  have e : (1 + q) * q ^ n * s0 = q ^ n * s0 + q ^ (n + 1) * s0 := by ring
  rw [e]
  linarith
