-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_flow_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:24.698651+00:00
-- url     : https://prove2.me/submissions/b31c978e-194d-430c-9f6a-5572e70187c2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_87.hex_99.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_linear_rate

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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n, μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * V / (1 - Real.sqrt (1 - α * κ))) := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  have hrate := section_7_price_corridor_noisy_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs
    hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep V hV
  set q := Real.sqrt (1 - α * κ) with hq
  set C := ∑ j, w j * ∑ ip, g j ip ^ 2 with hC
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    have : 0 < α * κ := mul_pos hα hκ0
    linarith
  have hV0 : 0 ≤ V := (Real.sqrt_nonneg _).trans (hV 0)
  have hgeom : ∀ n, ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
    intro n
    have hne : q ≠ 1 := hq1.ne
    rw [geom_sum_eq hne n]
    have e : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) (by linarith)
  intro n
  set s := Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  have hsn : s ≤ q ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + α * V / (1 - q) := by
    have h1 := hrate n
    have h2 : α * V * ∑ i ∈ Finset.range n, q ^ i ≤ α * V * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left (hgeom n) (mul_nonneg hα.le hV0)
    have e : α * V * (1 / (1 - q)) = α * V / (1 - q) := by ring
    linarith
  -- flow error is controlled by the price error (Lemma 4.1 and Cauchy–Schwarz)
  have hE : μ ^ 2 * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2 ≤ (∑ j, (lam n j - ls j) ^ 2 / w j) * C := by
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam n) xstar (xs (lam n))
      hxstar (hxs _ (hnn n))).2
    have hpt : ∀ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤
        (∑ j, (lam n j - ls j) ^ 2 / w j) * ∑ j, w j * g j ip ^ 2 := by
      intro ip
      have e : ∑ j, (lam n j - ls j) * g j ip =
          ∑ j, ((lam n j - ls j) / Real.sqrt (w j)) * (Real.sqrt (w j) * g j ip) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
        field_simp
      have e1 : ∀ j, ((lam n j - ls j) / Real.sqrt (w j)) ^ 2 = (lam n j - ls j) ^ 2 / w j :=
        fun j => by rw [div_pow, Real.sq_sqrt (hw j).le]
      have e2 : ∀ j, (Real.sqrt (w j) * g j ip) ^ 2 = w j * g j ip ^ 2 := fun j => by
        rw [mul_pow, Real.sq_sqrt (hw j).le]
      rw [e]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => (lam n j - ls j) / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * g j ip)
      simp only [e1, e2] at this
      exact this
    have hcs2 : ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤
        (∑ j, (lam n j - ls j) ^ 2 / w j) * C := by
      calc ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2
          ≤ ∑ ip, ((∑ j, (lam n j - ls j) ^ 2 / w j) * ∑ j, w j * g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => hpt ip
        _ = (∑ j, (lam n j - ls j) ^ 2 / w j) * ∑ ip, ∑ j, w j * g j ip ^ 2 := by
            rw [Finset.mul_sum]
        _ = (∑ j, (lam n j - ls j) ^ 2 / w j) * C := by
            rw [hC, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    linarith
  have hflow : μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤ Real.sqrt C * s := by
    have hE0 : 0 ≤ ∑ ip, (xs (lam n) ip - xstar ip) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hs, ← Real.sqrt_mul' _ (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le)]
    rw [← Real.sqrt_sq hμ.le, ← Real.sqrt_mul (sq_nonneg μ)]
    apply Real.sqrt_le_sqrt
    rw [mul_comm C]
    exact hE
  calc μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤ Real.sqrt C * s := hflow
    _ ≤ Real.sqrt C * (q ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + α * V / (1 - q)) :=
        mul_le_mul_of_nonneg_left hsn (Real.sqrt_nonneg _)
