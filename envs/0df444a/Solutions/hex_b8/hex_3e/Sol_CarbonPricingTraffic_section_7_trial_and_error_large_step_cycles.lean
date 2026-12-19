-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_large_step_cycles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:03:25.866758+00:00
-- url     : https://prove2.me/submissions/8482a84c-3ab1-4ff1-9dfc-f5a89a99ba28

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    ∀ xs : ℝ → N.Flow, (∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t) →
      ∀ lam : ℕ → ℝ, lam 0 = 0 →
        (∀ k, lam (k + 1) = max 0 (lam k + 8 * (N.G1 g (xs (lam k)) - 1 / 4))) →
        (∀ k, lam (2 * k) = 0 ∧ lam (2 * k + 1) = 2) ∧
        ¬ ∃ L : ℝ, Filter.Tendsto lam Filter.atTop (nhds L) := by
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
  intro xs hxs lam h0 hstep
  -- at prices t ≥ 1 nobody uses the polluting path
  have hhigh : ∀ t : ℝ, 1 ≤ t → ∀ y ∈ N.WE1 τ g t, y ⟨(), 0⟩ = 0 := by
    intro t ht y hy
    have hd := hy.1.2 ()
    rw [hsumP] at hd
    change y ⟨(), 0⟩ + y ⟨(), 1⟩ = 1 at hd
    have h0' := hy.1.1 ⟨(), 0⟩
    have h1 := hy.1.1 ⟨(), 1⟩
    by_contra hne
    have a0 : 0 < y ⟨(), 0⟩ := lt_of_le_of_ne h0' (Ne.symm hne)
    have hw := hy.2 () 0 1 a0
    change Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 0⟩ ≤
      Inst.pricedCost τ (N.single g) (fun _ => t) y ⟨(), 1⟩ at hw
    rw [hc0, hc1] at hw
    linarith
  have hG0 : N.G1 g (xs 0) = 1 / 2 := by
    rw [hG, heq 0 le_rfl one_pos (xs 0) (hxs 0 le_rfl)]; norm_num
  have hG2 : N.G1 g (xs 2) = 0 := by
    rw [hG, hhigh 2 (by norm_num) (xs 2) (hxs 2 (by norm_num))]
  have hcyc : ∀ k, lam (2 * k) = 0 ∧ lam (2 * k + 1) = 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using h0, ?_⟩
      rw [hstep 0, h0, hG0]; norm_num
    | succ k ih =>
      have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      have hz : lam (2 * (k + 1)) = 0 := by
        rw [e1, hstep (2 * k + 1), ih.2, hG2]; norm_num
      refine ⟨hz, ?_⟩
      rw [hstep (2 * (k + 1)), hz, hG0]; norm_num
  refine ⟨hcyc, ?_⟩
  rintro ⟨L, hL⟩
  have he : Filter.Tendsto (fun k => lam (2 * k)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  have ho : Filter.Tendsto (fun k => lam (2 * k + 1)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  have hL0 : L = 0 := tendsto_nhds_unique he (by simp only [fun k => (hcyc k).1]; exact tendsto_const_nhds)
  have hL2 : L = 2 := tendsto_nhds_unique ho (by simp only [fun k => (hcyc k).2]; exact tendsto_const_nhds)
  linarith
