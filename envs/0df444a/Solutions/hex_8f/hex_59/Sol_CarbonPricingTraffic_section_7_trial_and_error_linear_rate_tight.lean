-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_linear_rate_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:00.255488+00:00
-- url     : https://prove2.me/submissions/80b21828-84c6-4051-bd5e-81ae19445c1d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ xs : ℝ → N.Flow, (∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t) →
      ∀ lam : ℕ → ℝ, lam 0 = 0 →
        (∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - 1 / 4))) →
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 / 2 →
          1 / 2 * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t)) ∧
        ∀ k : ℕ, 1 / 2 - lam k = (1 - α * (1 / 2)) ^ k * (1 / 2) := by
  intro N τ g
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
  have hsumP : ∀ f : Fin 2 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hc0 : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 0⟩ = x ⟨(), 0⟩ + t := by
    intro t x
    simp [Inst.pricedCost, Inst.single, τ, g]
  have hc1 : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 1⟩ = x ⟨(), 1⟩ := by
    intro t x
    simp [Inst.pricedCost, Inst.single, τ, g]
  have hall : ∀ p : N.Path, p = ⟨(), 0⟩ ∨ p = ⟨(), 1⟩ := by
    rintro ⟨⟨⟩, q⟩; fin_cases q <;> simp
  have hG : ∀ x : N.Flow, N.G1 g x = x ⟨(), 0⟩ := by
    intro x; simp only [Inst.G1, hsum, g]; simp
  -- every equilibrium at a price t ∈ [0,1) puts (1 - t)/2 on the priced path
  have heq : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ y ∈ N.WE1 τ g t, y ⟨(), 0⟩ = (1 - t) / 2 := by
    intro t ht0 ht1 y hy
    have hd := hy.1.2 ()
    rw [hsumP] at hd
    change y ⟨(), 0⟩ + y ⟨(), 1⟩ = 1 at hd
    have h0 := hy.1.1 ⟨(), 0⟩
    have h1 := hy.1.1 ⟨(), 1⟩
    have a0 : 0 < y ⟨(), 0⟩ := by
      by_contra hle; push Not at hle
      have hw := hy.2 () 1 0 (by linarith)
      change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ at hw
      rw [hc0, hc1] at hw; linarith
    have a1 : 0 < y ⟨(), 1⟩ := by
      by_contra hle; push Not at hle
      have hw := hy.2 () 0 1 a0
      change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ at hw
      rw [hc0, hc1] at hw; linarith
    have hw0 := hy.2 () 0 1 a0
    have hw1 := hy.2 () 1 0 a1
    change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ ≤
      Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ at hw0
    change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ ≤
      Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ at hw1
    rw [hc0, hc1] at hw0 hw1
    linarith
  intro α hα hα1 xs hxs lam h0 hstep
  have hGx : ∀ t, 0 ≤ t → t < 1 → N.G1 g (xs t) = (1 - t) / 2 := fun t ht0 ht1 => by
    rw [hG, heq t ht0 ht1 (xs t) (hxs t ht0)]
  refine ⟨fun s t hs hst ht => ?_, fun k => ?_⟩
  · rw [hGx s hs (by linarith), hGx t (by linarith) (by linarith)]
    linarith
  · have hr0 : 0 ≤ 1 - α * (1 / 2) := by linarith
    have hr1 : 1 - α * (1 / 2) ≤ 1 := by linarith
    induction k with
    | zero => rw [h0]; norm_num
    | succ k ih =>
      have hpow : (1 - α * (1 / 2)) ^ k ≤ 1 := pow_le_one₀ hr0 hr1
      have hpow0 : 0 ≤ (1 - α * (1 / 2)) ^ k := pow_nonneg hr0 k
      have hlk : lam k = 1 / 2 - (1 - α * (1 / 2)) ^ k * (1 / 2) := by linarith
      have hl0 : 0 ≤ lam k := by rw [hlk]; nlinarith
      have hl1 : lam k < 1 := by rw [hlk]; nlinarith
      rw [hstep k, hGx (lam k) hl0 hl1]
      have hin : 0 ≤ lam k + α * ((1 - lam k) / 2 - 1 / 4) := by
        rw [hlk]; nlinarith
      rw [max_eq_right hin, hlk, pow_succ]
      ring
