-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_margin_loss_le_exp_objective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:28:55.917621+00:00
-- url     : https://prove2.me/submissions/ef49ae8c-0936-4d2c-b490-0c6f49e65ec5

import Mathlib
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2

open FoundationsML.MultiClass

lemma key_i {X : Type*} (k : ℕ) (hk : 2 ≤ k) (ρ : ℝ) (hρ : 0 < ρ) (x : X) (y : Fin k)
    (g : X × Fin k → ℝ) :
    MarginLossFunction ρ (MarginFunction g x y) ≤
      Real.exp ρ * ∑ l ∈ Finset.univ.erase y, Real.exp (-(g (x, y) - g (x, l))) := by
  have hnn : 0 ≤ Real.exp ρ * ∑ l ∈ Finset.univ.erase y, Real.exp (-(g (x, y) - g (x, l))) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun l _ => (Real.exp_pos _).le)
  have hΦ1 : MarginLossFunction ρ (MarginFunction g x y) ≤ 1 := by
    unfold MarginLossFunction
    split_ifs with h1 h2
    · exact le_rfl
    · have : 0 < MarginFunction g x y / ρ := div_pos (lt_of_not_ge h1) hρ
      linarith
    · norm_num
  by_cases hmar : MarginFunction g x y ≤ ρ
  · have hne : ({y' : Fin k | y' ≠ y} : Set (Fin k)).Nonempty := by
      by_cases hy : (y : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    obtain ⟨l, hl, hleq⟩ := (hne.image (fun y' => g (x, y'))).csSup_mem ((Set.toFinite _).image _)
    have hly : l ≠ y := hl
    have hm2 : g (x, y) - g (x, l) ≤ ρ := by
      have : MarginFunction g x y = g (x, y) - g (x, l) := by
        unfold MarginFunction; rw [← hleq]
      linarith
    have h1 : 1 ≤ Real.exp ρ * Real.exp (-(g (x, y) - g (x, l))) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc MarginLossFunction ρ (MarginFunction g x y) ≤ 1 := hΦ1
      _ ≤ Real.exp ρ * Real.exp (-(g (x, y) - g (x, l))) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun l => Real.exp (-(g (x, y) - g (x, l))))
            (fun l _ => (Real.exp_pos _).le) (Finset.mem_erase.2 ⟨hly, Finset.mem_univ _⟩))
          (Real.exp_pos _).le
  · have : MarginLossFunction ρ (MarginFunction g x y) = 0 := by
      unfold MarginLossFunction
      rw [if_neg (by linarith [lt_of_not_ge hmar]), if_neg hmar]
    rw [this]; exact hnn

theorem solution {X : Type*} (k m : ℕ) (hk : 2 ≤ k)
    (ρ : ℝ) (hρ : 0 < ρ) (S : Fin m → X) (f : X → Fin k) (g : X × Fin k → ℝ) :
    EmpiricalMarginLoss ρ S f g ≤
      (Real.exp ρ / (m : ℝ)) * ∑ i, ∑ l ∈ Finset.univ.erase (f (S i)),
        Real.exp (-(g (S i, f (S i)) - g (S i, l))) := by
  have hE : EmpiricalMarginLoss ρ S f g =
      (1 / (m : ℝ)) * ∑ i, MarginLossFunction ρ (MarginFunction g (S i) (f (S i))) := by
    unfold EmpiricalMarginLoss; ring
  have key : ∀ i, MarginLossFunction ρ (MarginFunction g (S i) (f (S i))) ≤
      Real.exp ρ * ∑ l ∈ Finset.univ.erase (f (S i)), Real.exp (-(g (S i, f (S i)) - g (S i, l))) := by
    intro i
    exact key_i k hk ρ hρ (S i) (f (S i)) g
  rw [hE]
  calc (1 / (m : ℝ)) * ∑ i, MarginLossFunction ρ (MarginFunction g (S i) (f (S i)))
      ≤ (1 / (m : ℝ)) * ∑ i, Real.exp ρ * ∑ l ∈ Finset.univ.erase (f (S i)),
          Real.exp (-(g (S i, f (S i)) - g (S i, l))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => key i) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

