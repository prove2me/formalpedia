-- Prove2me | solution 1 for FoundationsRL.OnlineLearning.eq_1_33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:20:22.411616+00:00
-- url     : https://prove2.me/submissions/1b69a848-f7e6-4e9d-8bf7-ffb74fdd6a1c

import Mathlib
import Definitions.hex_7a.hex_28.Def_FoundationsRL_OnlineLearning_ExponentialWeights
import Theorems.hex_4f.hex_61.Thm_FoundationsRL_OnlineLearning_eq_1_32

namespace EWVIII33
open FoundationsRL.OnlineLearning

theorem potential_zero {X Y Y' : Type*} (F : Finset (X → Y')) (ℓ : Y' → Y → ℝ) (η : ℝ)
    (x : ℕ → X) (y : ℕ → Y) : potential ℓ F η x y 0 = -Real.log F.card := by
  simp [potential, ewWeight, cumLoss]

theorem potential_le {X Y Y' : Type*} (F : Finset (X → Y')) (ℓ : Y' → Y → ℝ) (η : ℝ)
    (x : ℕ → X) (y : ℕ → Y) (T : ℕ) (fstar : X → Y') (hfstar : fstar ∈ F) :
    potential ℓ F η x y T ≤ η * ∑ t ∈ Finset.range T, ℓ (fstar (x t)) (y t) := by
  have h1 : ewWeight ℓ η x y T fstar ≤ ∑ f ∈ F, ewWeight ℓ η x y T f :=
    Finset.single_le_sum (f := fun f => ewWeight ℓ η x y T f)
      (fun f _ => (Real.exp_pos _).le) hfstar
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  simp only [potential]
  change Real.log (ewWeight ℓ η x y T fstar) ≤ _ at h2
  have : Real.log (ewWeight ℓ η x y T fstar) = -η * ∑ t ∈ Finset.range T, ℓ (fstar (x t)) (y t) := by
    simp [ewWeight, cumLoss]
  linarith

end EWVIII33

open FoundationsRL.OnlineLearning in
theorem solution {X Y Y' : Type*} (F : Finset (X → Y')) (hF : F.Nonempty) (ℓ : Y' → Y → ℝ)
    (hℓ : ∀ f ∈ F, ∀ x y, ℓ (f x) y ∈ Set.Icc (0 : ℝ) 1)
    (x : ℕ → X) (y : ℕ → Y) (T : ℕ) (fstar : X → Y') (hfstar : fstar ∈ F) :
    ∑ t ∈ Finset.range T,
        (∑ f ∈ F, ewDist ℓ F (Real.sqrt (8 * Real.log F.card / T)) x y t f * ℓ (f (x t)) (y t) -
          ℓ (fstar (x t)) (y t)) ≤
      Real.sqrt (T * Real.log F.card / 2) := by
  set L := Real.log F.card with hLdef
  set η := Real.sqrt (8 * L / T) with hηdef
  have hN : 1 ≤ F.card := Finset.card_pos.2 hF
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  rcases hL0.lt_or_eq with hL | hL
  · -- main case
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
    have h32 := FoundationsRL.OnlineLearning.eq_1_32 F hF ℓ hℓ η hη x y T
    rw [EWVIII33.potential_zero] at h32
    have hpl := EWVIII33.potential_le F ℓ η x y T fstar hfstar
    set s := Real.sqrt (T * L / 2) with hsdef
    have hη2 : η ^ 2 = 8 * L / T := Real.sq_sqrt (by positivity)
    have hηs : η * s = 2 * L := by
      rw [hηdef, hsdef, ← Real.sqrt_mul (by positivity)]
      have : 8 * L / T * (T * L / 2) = (2 * L) ^ 2 := by field_simp; ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hTη : (T : ℝ) * η ^ 2 / 8 = L := by rw [hη2]; field_simp
    rw [Finset.sum_sub_distrib]
    have key : η * (∑ t ∈ Finset.range T, ∑ f ∈ F, ewDist ℓ F η x y t f * ℓ (f (x t)) (y t) -
        ∑ t ∈ Finset.range T, ℓ (fstar (x t)) (y t)) ≤ η * s := by
      rw [mul_sub, hηs]; linarith
    exact le_of_mul_le_mul_left key hη
  · -- |F| = 1
    have hcard : F.card = 1 := by
      have : (F.card : ℝ) = 1 := by
        rcases Real.log_eq_zero.1 hL.symm with h | h | h
        · exfalso; have : (1 : ℝ) ≤ F.card := by exact_mod_cast hN
          linarith
        · exact h
        · exfalso; have : (0 : ℝ) ≤ F.card := by positivity
          linarith
      exact_mod_cast this
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 hcard
    have hgs : fstar = g := by rw [hg] at hfstar; simpa using hfstar
    subst hgs
    have hq : ∀ t, ewDist ℓ F η x y t fstar = 1 := by
      intro t; simp only [ewDist, hg, Finset.sum_singleton]
      exact div_self (Real.exp_pos _).ne'
    have : ∀ t ∈ Finset.range T, (∑ f ∈ F, ewDist ℓ F η x y t f * ℓ (f (x t)) (y t) -
        ℓ (fstar (x t)) (y t)) = 0 := by
      intro t _; rw [hg, Finset.sum_singleton, ← hg, hq]; ring
    rw [Finset.sum_eq_zero this]
    exact Real.sqrt_nonneg _
