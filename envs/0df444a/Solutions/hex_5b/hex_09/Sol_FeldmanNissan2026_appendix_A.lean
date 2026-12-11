-- Prove2me | solution 1 for FeldmanNissan2026.appendix_A
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:56:28.355867+00:00
-- url     : https://prove2.me/submissions/0fea9f4e-b9e8-4e65-8670-a6eba47e8e55

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

namespace FNAux

open FeldmanNissan2026

/-- The 2-maximin share of a natural-valued valuation, computed in `ℕ`. -/
def natMu2 {m : ℕ} (w : Fin m → ℕ) (S : Finset (Fin m)) : ℕ :=
  S.powerset.sup' (Finset.powerset_nonempty S) fun A => min (∑ g ∈ A, w g) (∑ g ∈ S \ A, w g)

theorem mu2_cast {m : ℕ} (w : Fin m → ℕ) (S : Finset (Fin m)) :
    mu2 (fun g => (w g : ℝ)) S = (natMu2 w S : ℝ) := by
  unfold mu2 natMu2 val
  rw [Finset.comp_sup'_eq_sup'_comp (Finset.powerset_nonempty S) (Nat.cast : ℕ → ℝ)
    (fun x y => Nat.cast_max x y)]
  apply Finset.sup'_congr _ rfl
  intro A _
  simp [Nat.cast_min]

theorem feasible_iff {m : ℕ} (w : Fin m → ℕ) (n : ℕ) (A : Finset (Fin m)) :
    IsFeasible (fun g => (w g : ℝ)) n 1 A ↔
      ∃ Y : Fin m → Option (Fin (n - 1)), (∀ g, Y g = none ↔ g ∈ A) ∧
        ∀ j : Fin (n - 1),
          natMu2 w (A ∪ Finset.univ.filter fun g => Y g = some j) ≤ ∑ g ∈ A, w g := by
  unfold IsFeasible
  refine exists_congr fun Y => and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [one_mul, mu2_cast]
  unfold val
  rw [← Nat.cast_sum, Nat.cast_le]

end FNAux

open FeldmanNissan2026

theorem solution :
    ¬ IsFeasible vAppA 3 1 {0, 1, 2} ∧ ¬ IsFeasible vAppA 3 1 {3} ∧
      IsFeasible (![6, 6, 6] : Fin 3 → ℝ) 2 1 {0} := by
  have e1 : vAppA = fun g => ((![1, 4, 4, 6, 6, 6] : Fin 6 → ℕ) g : ℝ) := by
    funext g; fin_cases g <;> simp [vAppA]
  have e2 : (![6, 6, 6] : Fin 3 → ℝ) = fun g => ((![6, 6, 6] : Fin 3 → ℕ) g : ℝ) := by
    funext g; fin_cases g <;> simp
  rw [e1, e2, FNAux.feasible_iff, FNAux.feasible_iff, FNAux.feasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
