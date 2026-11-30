-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:57:28.884366+00:00
-- url     : https://prove2.me/submissions/1f885833-0255-4faf-97a8-a9ec35d32bab

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

theorem solution {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
    (P : CellPartition d) (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ)
    (m lam : ℝ) (hm : 0 ≤ m) (hlam : 0 ≤ lam)
    (hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → (k ℓ : ℝ) ≤ m * Real.exp (lam / ℓ))
    (y : Vec d) (γ : ℝ) (hγlo : 1 / (d : ℝ) ≤ γ) (hγhi : γ ≤ 1) :
    CountLe (nearCells K P ρ γ y) (m * Real.exp (2 * lam * γ)) := by
  obtain ⟨hd, hρ, hsec⟩ := hP
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ : 0 < γ := lt_of_lt_of_le (by positivity) hγlo
  set ℓ : ℕ := ⌊1 / γ⌋₊ with hℓ
  have hinv1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have hinvd : 1 / γ ≤ d := by
    rw [div_le_iff₀ hγ]; rw [div_le_iff₀ hdR] at hγlo; linarith
  have hℓ1 : 1 ≤ ℓ := Nat.le_floor (by exact_mod_cast hinv1)
  have hℓd : ℓ ≤ d := Nat.floor_le_of_le hinvd
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓle : (ℓ : ℝ) ≤ 1 / γ := Nat.floor_le (by positivity)
  have hℓlt : 1 / γ < ℓ + 1 := Nat.lt_floor_add_one _
  have hγℓ : γ ≤ 1 / (ℓ : ℝ) := by
    rw [le_div_iff₀ hℓpos]; rw [le_div_iff₀ hγ] at hℓle; linarith
  have hℓγ : 1 / (ℓ : ℝ) ≤ 2 * γ := by
    rw [div_le_iff₀ hℓpos]
    rw [div_lt_iff₀ hγ] at hℓlt
    nlinarith
  obtain ⟨-, -, hcount⟩ := (hsec ℓ hℓ1 hℓd).2
  have hsymm : ∀ z : Vec d, kNorm K (-z) = kNorm K z :=
    gauge_neg (fun x hx => (hK.2.2.1 x).1 hx)
  intro t ht
  have hsub : ∀ c ∈ t, c ∈ intersectingCells K P y (1 / (ℓ : ℝ) * ρ) := by
    intro c hc
    have hc' := ht c hc
    simp only [nearCells, cellDistance, Set.mem_ofPred_eq] at hc'
    have hne : ((fun x => kNorm K (y - x)) '' c.val).Nonempty :=
      (P.nonempty c.val c.property).image _
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc'
    refine ⟨x, hx, ?_⟩
    have : kNorm K (x - y) = kNorm K (y - x) := by rw [← hsymm, neg_sub]
    rw [this]
    exact le_trans hlt.le (mul_le_mul_of_nonneg_right hγℓ hρ.le)
  have h1 := hcount y t hsub
  refine le_trans h1 (le_trans (hk ℓ hℓ1 hℓd) ?_)
  apply mul_le_mul_of_nonneg_left _ hm
  apply Real.exp_le_exp.2
  rw [div_eq_mul_one_div]
  nlinarith
