-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.collision_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:24:10.914288+00:00
-- url     : https://prove2.me/submissions/1b9ec887-3fb3-43c4-bf8d-59e25a1fd083

import Mathlib
set_option autoImplicit false
theorem solution (N : ℕ) (f : Fin N → Fin N) :
    (((Finset.univ ×ˢ Finset.univ).filter (fun x : Fin N × Fin N => f x.1 = f x.2)).card : ℝ) /
        (N : ℝ) ^ 2 =
      ∑ r : Fin N, (((Finset.univ.filter (fun x => f x = r)).card : ℝ) / N) ^ 2 := by
  have hcard : ((Finset.univ ×ˢ Finset.univ).filter (fun x : Fin N × Fin N => f x.1 = f x.2)).card
      = ∑ r : Fin N, (Finset.univ.filter (fun x => f x = r)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin N × Fin N => f x.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro r _
    have : ((Finset.univ ×ˢ Finset.univ).filter (fun x : Fin N × Fin N => f x.1 = f x.2)).filter
        (fun x => f x.1 = r) =
        (Finset.univ.filter (fun x => f x = r)) ×ˢ (Finset.univ.filter (fun x => f x = r)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.trans h2.symm, h1⟩
    rw [this, Finset.card_product, sq]
  rw [hcard]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [div_pow]
