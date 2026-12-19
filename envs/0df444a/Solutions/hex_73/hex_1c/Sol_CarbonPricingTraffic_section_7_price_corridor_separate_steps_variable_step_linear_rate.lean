-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_step_linear_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:23:58.929754+00:00
-- url     : https://prove2.me/submissions/3da553f9-7df1-4a0b-beaa-44945fbf5fba

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_9f.hex_8a.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηκ : ∀ k, η k * κ ≤ 1)
    (hηC : ∀ k, η k * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
        (∏ k ∈ Finset.range n, (1 - η k * κ)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j ∧
      (∏ k ∈ Finset.range n, (1 - η k * κ)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j ≤
        Real.exp (-(κ * ∑ k ∈ Finset.range n, η k)) * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
  set S : ℕ → ℝ := fun n => ∑ j, (lam n j - ls j) ^ 2 / w j with hS
  have hS0 : ∀ n, 0 ≤ S n := fun n => Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have one : ∀ k, S (k + 1) ≤ (1 - η k * κ) * S k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => min (hi j) (max (lo j)
        (l' j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs l') - B j)))) n
    have h := section_7_price_corridor_separate_steps_linear_rate N τ μ hμ hsm g B w
      hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ (η k) (hη k) (hηκ k) (hηC k) lam'
      (fun j => hnn k j) (fun n j => rfl) 1
    have hl1 : lam' 1 = lam (k + 1) := funext fun j => (hstep k j).symm
    have hl0 : lam' 0 = lam k := rfl
    rw [hl1, hl0, pow_one] at h
    exact h
  have hfac : ∀ k, 0 ≤ 1 - η k * κ := fun k => by linarith [hηκ k]
  intro n
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      calc S (n + 1) ≤ (1 - η n * κ) * S n := one n
        _ ≤ (1 - η n * κ) * ((∏ k ∈ Finset.range n, (1 - η k * κ)) * S 0) :=
          mul_le_mul_of_nonneg_left ih (hfac n)
        _ = (∏ k ∈ Finset.range n, (1 - η k * κ)) * (1 - η n * κ) * S 0 := by ring
  · refine mul_le_mul_of_nonneg_right ?_ (hS0 0)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun k _ => hfac k) fun k _ => ?_
    have := Real.add_one_le_exp (-(κ * η k))
    linarith
